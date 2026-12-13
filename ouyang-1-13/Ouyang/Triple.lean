module

public import Ouyang.TwoDirections

/-! Üç ardışık ötelemenin en az dört yeni değer vermesi. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T Q : Finset (ZMod p)} {d u v : ZMod p}

theorem card_pair_growth (B : Finset (ZMod p)) (u v : ZMod p) :
    (B + {u,v}).card = B.card + loss B B (u-v) := by
  rw [shifted_pair, ← card_sdiff_add_card, ← loss_between, shifted_card, add_comm]

private theorem no_isolated_gap (hp : p.Prime) (ho : Obstruction A B T)
    (hd : d ≠ 0) (hl : loss B B d ≤ 2) :
    Disjoint (shifted B d \ B) (shifted B (-d) \ B) := by
  obtain ⟨u,l,g,s,w,h,hg,hgw⟩ := spaced_blocks hp ho hd hl
  have ⟨hl',_,hs,_,he,_,hm⟩ := h
  rw [disjoint_left]
  intro y hy hy'
  obtain ⟨hp₁,hn⟩ := mem_sdiff.mp hy
  obtain ⟨hp₂,_⟩ := mem_sdiff.mp hy'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp₁
  obtain ⟨b,hb,hba⟩ := mem_image.mp hp₂
  have eq : b = a + d + d := by rw [← hba]; abel
  obtain ⟨i,hi,rfl⟩ := term_index hp hd u a
  have hi' := (hm _ hi).mp ha
  rw [← term_next, hm _ (by omega)] at hn
  rw [eq, ← term_next, ← term_next] at hb
  by_cases hi'' : i+2 < p
  · rw [hm _ hi''] at hb
    omega
  · omega

theorem triple_growth (hp : p.Prime) (ho : Obstruction A B T)
    (hd : d ≠ 0) (hl : loss B B d ≤ 2) :
    B.card + 4 ≤ (B + ({0,d,-d} : Finset (ZMod p))).card := by
  have hnot : 2 ≤ loss B B d := by
    by_contra! h
    exact no_run_obstruction hp ho (Or.inr ⟨hd, by omega⟩)
  have hleft : (shifted B d \ B) ∪ (shifted B (-d) \ B) ⊆
      (B + ({0,d,-d} : Finset (ZMod p))) \ B := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact mem_sdiff.mpr ⟨shifted_subset_add (by simp) (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    · exact mem_sdiff.mpr ⟨shifted_subset_add (by simp) (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have hsub : B ⊆ B + ({0,d,-d} : Finset (ZMod p)) :=
    fun z hz => mem_add.mpr ⟨_,hz,0,by simp,add_zero z⟩
  have hle := card_le_card hleft
  rw [card_union_of_disjoint (no_isolated_gap hp ho hd hl),
    card_sdiff_of_subset hsub, ← loss, ← loss, loss_self_neg] at hle
  omega

/-- Bir toplam kümesi büyük değilse Q içindeki uzun bir dizinin artışını
önce çift, sonra üçlü kullanarak hesaplayabiliriz. -/
theorem no_progression_partner (hp : p.Prime) (ho : Obstruction A B T)
    (hQ : 3 ≤ Q.card) (hsmall : (B+Q).card ≤ B.card + Q.card)
    (hcap : (B+Q).card < p) (hr : OneRun Q d) : False := by
  have ⟨hd,hl⟩ := hr
  let P := Q ∩ shifted Q (-d)
  let C := P ∩ shifted Q d
  have hP : Q.card ≤ P.card + 1 := by
    have hh := card_sdiff_add_card_inter Q (shifted Q (-d))
    rw [loss_reverse, loss_self_neg] at hh
    unfold P
    omega
  have hC : P.card ≤ C.card + 1 := by
    have hh := card_sdiff_add_card_inter P (shifted Q d)
    have he : P \ shifted Q d ⊆ Q \ shifted Q d :=
      fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩
    have hle := card_le_card he
    rw [loss_reverse] at hle
    unfold C
    omega
  have hpos : {0,d} + P ⊆ Q := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨hb,hb'⟩ := mem_inter.mp hb
    rcases mem_insert.mp ha with rfl|ha
    · simpa
    have he := mem_singleton.mp ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb'
    rwa [he, show d + (c + -d) = c by abel]
  have hmid : {0,d,-d} + C ⊆ Q := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨hb,hb'⟩ := mem_inter.mp hb
    by_cases hneg : a = -d
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hb'
      rwa [hneg, show -d + (c + d) = c by abel]
    exact hpos (mem_add.mpr ⟨a,by simpa [hneg] using ha,b,hb,rfl⟩)
  have haux (X Y : Finset (ZMod p)) (hx : X.Nonempty) (hy : Y.Nonempty)
      (hsub : X + Y ⊆ Q) : (B+X).card + Y.card ≤ B.card + Q.card + 1 := by
    have h₁ := ZMod.cauchy_davenport hp (ho.2.1.add hx) hy
    rw [add_assoc] at h₁
    have h₂ := card_le_card (Finset.add_subset_add_left (s := B) hsub)
    omega
  have h₁ := haux _ _ (insert_nonempty _ _) (card_pos.mp (by omega)) hpos
  rw [card_pair_growth, zero_sub, loss_self_neg] at h₁
  have h₂ := haux _ _ (insert_nonempty _ _) (card_pos.mp (by omega)) hmid
  have h₃ := triple_growth hp ho hd (by omega)
  omega

end Ouyang
