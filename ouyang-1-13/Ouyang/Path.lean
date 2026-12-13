module

public import Ouyang.Four

/-!
Toplamları iki bağımsız doğal sayı ağırlığıyla sıralayabiliyorsak,
iki uç satır ve ortak bir sütun kullanarak gerekli sayıda toplam seçebiliriz.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B T : Finset (ZMod p)} {f : ZMod p → ZMod p}

/-- Tablonun aynı değeri veren hücrelerine aynı ağırlığı atan bir
doğrusal sıralama. İki eksendeki ağırlıklar kendi içlerinde farklıdır. -/
def Rectifiable (A B : Finset (ZMod p)) : Prop :=
  ∃ w g h : ZMod p → ℕ, Function.Injective g ∧ Function.Injective h ∧
    ∀ a ∈ A, ∀ b ∈ B, w (a + b) = g a + h b

theorem Rectifiable.symm (h : Rectifiable A B) : Rectifiable B A := by
  obtain ⟨w, g, h, hg, hh, he⟩ := h
  exact ⟨w, h, g, hh, hg, fun b hb a ha => by
    rw [add_comm b, he a ha b hb, add_comm]⟩

private theorem row_keep (A : Finset (ZMod p)) (b c : ZMod p) :
    A.card ≤ (row A b c).card + 1 := by
  by_cases hc : c ∈ A
  · rw [row_size hc]
    omega
  · rw [row, erase_eq_of_notMem hc, card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    omega

private theorem inner_column (A B : Finset (ZMod p)) (f : ZMod p → ZMod p)
    (hlt : B.card < A.card) : ∃ x ∈ A, ∀ b ∈ B, x ≠ f b := by
  have hle : ¬ A ⊆ B.image f := fun h => (hlt.not_ge ((card_le_card h).trans card_image_le))
  obtain ⟨x, hx, hx'⟩ := not_subset.mp hle
  exact ⟨x, hx, fun b hb h => hx' (mem_image.mpr ⟨b, hb, h.symm⟩)⟩

/-- Ortadaki bütün satırlarda izinli bir sütun seçilir. Uç satırlardan
bu sütunu da kapsayan sol ve sağ parçaları alırız. -/
theorem rectifiable_bound (hr : Rectifiable A B) (hn : 2 ≤ B.card)
    (hsize : B.card ≤ A.card) (f : ZMod p → ZMod p) : LowerBound A B f := by
  obtain ⟨w, g, h, _, hi, he⟩ := hr
  have hb : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨l, hl, hmin⟩ := exists_min_image B h hb
  obtain ⟨r, hr, hmax⟩ := exists_max_image B h hb
  have hlr : h l < h r := by
    by_contra! hrev
    have hsmall : B.card ≤ 1 := by
      rw [card_le_one]
      intro b hb' c hc
      apply hi
      have := hmin b hb'
      have := hmax b hb'
      have := hmin c hc
      have := hmax c hc
      omega
    omega
  have hne : r ≠ l := by intro h₀; rw [h₀] at hlr; omega
  let M := (B.erase l).erase r
  have hm : M.card + 2 = B.card := by
    simp only [M, card_erase_of_mem (mem_erase.mpr ⟨hne, hr⟩), card_erase_of_mem hl]
    omega
  obtain ⟨x, hx, hfree⟩ := inner_column A M f (by omega)
  let L := A.filter fun a => g a ≤ g x
  let R := A.filter fun a => g x ≤ g a
  have hsplit : A.card + 1 ≤ L.card + R.card := by
    have hjoin : L ∪ R = A := by
      ext a
      simp only [L, R, mem_union, mem_filter]
      exact ⟨fun h₀ => h₀.elim And.left And.left, fun ha =>
        (le_total (g a) (g x)).imp (And.intro ha) (And.intro ha)⟩
    have hmid : (L ∩ R).Nonempty :=
      ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨hx, le_rfl⟩, mem_filter.mpr ⟨hx, le_rfl⟩⟩⟩
    have heq := card_union_add_card_inter L R
    rw [hjoin] at heq
    have := hmid.card_pos
    omega
  let U := row L l (f l)
  let V := row R r (f r)
  let W := M.image (fun b => x + b)
  have hw : W.card = M.card :=
    card_image_of_injective _ (fun _ _ h₀ => add_left_cancel h₀)
  have hu (z) (hz : z ∈ U) : z ∈ restricted A B f ∧ w z ≤ g x + h l := by
    obtain ⟨a, ha, hn, rfl⟩ := mem_row.mp hz
    obtain ⟨ha, hga⟩ := mem_filter.mp ha
    exact ⟨mem_restricted.mpr ⟨l, hl, a, ha, hn, rfl⟩,
      by rw [he a ha l hl]; omega⟩
  have hv (z) (hz : z ∈ V) : z ∈ restricted A B f ∧ g x + h r ≤ w z := by
    obtain ⟨a, ha, hn, rfl⟩ := mem_row.mp hz
    obtain ⟨ha, hga⟩ := mem_filter.mp ha
    exact ⟨mem_restricted.mpr ⟨r, hr, a, ha, hn, rfl⟩,
      by rw [he a ha r hr]; omega⟩
  have hc (z) (hz : z ∈ W) :
      z ∈ restricted A B f ∧ g x + h l < w z ∧ w z < g x + h r := by
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hz
    have hnx := hfree b hb'
    obtain ⟨hbr, hbl'⟩ := mem_erase.mp hb'
    obtain ⟨hbl, hb⟩ := mem_erase.mp hbl'
    have hlb := lt_of_le_of_ne (hmin b hb) (fun eq => hbl (hi eq.symm))
    have hbr' := lt_of_le_of_ne (hmax b hb) (fun eq => hbr (hi eq))
    refine ⟨mem_restricted.mpr ⟨b, hb, x, hx, hnx, rfl⟩, ?_⟩
    rw [he x hx b hb]
    omega
  have hdis : Disjoint U V := disjoint_left.mpr fun z hz hz' => by
    have := (hu z hz).2
    have := (hv z hz').2
    omega
  have hdis' : Disjoint (U ∪ V) W := by
    apply disjoint_left.mpr
    intro z hz hz'
    have ⟨_, hlow, hhigh⟩ := hc z hz'
    rcases mem_union.mp hz with h₀ | h₀
    · exact hlow.not_ge (hu z h₀).2
    · exact hhigh.not_ge (hv z h₀).2
  have hsub : U ∪ V ∪ W ⊆ restricted A B f := by
    intro z hz
    rcases mem_union.mp hz with h₀ | h₀
    · exact (mem_union.mp h₀).elim (fun h₁ => (hu z h₁).1) (fun h₁ => (hv z h₁).1)
    · exact (hc z h₀).1
  have hcount := card_le_card hsub
  rw [card_union_of_disjoint hdis', card_union_of_disjoint hdis, hw] at hcount
  have hlu : L.card ≤ U.card + 1 := row_keep L l (f l)
  have hrv : R.card ≤ V.card + 1 := row_keep R r (f r)
  unfold LowerBound
  omega

/-- Bir engelde sıradan toplam kümesi en az dört kalıntıyı dışarıda bırakır. -/
theorem obstruction_gap (hp : p.Prime) (h : Obstruction A B T) :
    ∃ s : ZMod p, s ∉ A + B := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f, _, hfail⟩ := failure_of_obstruction hp h
  have hsub : A + B ⊆ restricted A B f ∪ B.image (fun b => f b + b) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
    by_cases he : a = f b
    · exact mem_union_right _ (mem_image.mpr ⟨b, hb, by rw [he]⟩)
    · exact mem_union_left _ (mem_restricted.mpr ⟨b, hb, a, ha, he, rfl⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hi : (B.image (fun b => f b + b)).card ≤ B.card := card_image_le
  have hcap := h.2.2.2.1
  unfold LowerBound at hfail
  have hgap : (A + B)ᶜ.Nonempty := by
    rw [← card_pos, card_compl, ZMod.card]
    omega
  obtain ⟨s, hs⟩ := hgap
  exact ⟨s, mem_compl.mp hs⟩

end Ouyang
