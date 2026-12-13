module

public import Ouyang.WideGrowth

/-! Birinci ve ikinci adımda elde edilen toplam kazancı ayrı eşiklerde toplama. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise

theorem twin_levels {α : Type*} (U V : Finset α) (f g : α → ℕ) (lo h₁ h₂ : ℕ)
    (h : ∀ j, (U.filter fun u => j < f u).card +
      (if lo ≤ j ∧ j < h₁ then 2 else 0) + (if lo ≤ j ∧ j < h₂ then 1 else 0) ≤
      (V.filter fun v => j < g v).card) :
    (∑ u ∈ U, f u) + 2*(h₁-lo) + (h₂-lo) ≤ ∑ v ∈ V, g v := by
  let M := (∑ u ∈ U, f u) + (∑ v ∈ V, g v) + h₁ + h₂
  have ht := sum_le_sum (s := range M) (fun j _ => h j)
  have cnt (m k : ℕ) (hm : m ≤ M) :
      (∑ j ∈ range M, if lo ≤ j ∧ j < m then k else 0) = k*(m-lo) := by
    rw [← sum_filter,show (range M).filter (fun i => lo ≤ i ∧ i < m) = Ico lo m by
      ext j;simp only [mem_range,mem_filter,mem_Ico];omega]
    rw [sum_const,smul_eq_mul,Nat.card_Ico,Nat.mul_comm]
  rw [sum_add_distrib,sum_add_distrib,sum_levels U f (by unfold M; omega),
      sum_levels V g (by unfold M; omega),cnt h₁ 2 (by unfold M;omega),
      cnt h₂ 1 (by unfold M;omega),one_mul] at ht
  exact ht

variable {p a b c e : ℕ} [NeZero p] {A B T X Y : Finset (ZMod p)}

theorem wide_extra (hp : p.Prime) (ho : Obstruction A B T) (hn : 65 ≤ B.card)
    (h : Avoids X B Y) (hc : 1 < c) (hpeak : ∃ z, hits X Y z = c)
    (P R : Finset (ZMod p)) (ha : a ≤ e)
    (hp₁ : 2 ≤ P.card) (hp₂ : P ⊆ Bᶜ) (hp₃ : ∀ u ∈ P, hits X Y u ≤ a)
    (he : B.card+5 ≤ (below (hits X Y) e).card)
    (hr₁ : 4 ≤ R.card) (hr₂ : R ⊆ Bᶜ) (hr₃ : ∀ u ∈ R, b ≤ hits X Y u) :
    (∑ u ∈ (univ : Finset (ZMod p)).erase 0, excess X Y 1 c u) +
      2 * (weight 1 c X.card a - weight 1 c X.card b) +
      (weight 1 c X.card e - weight 1 c X.card b) ≤
      ∑ v ∈ Bᶜ, weight 1 c X.card (hits X Y v) := by
  have hb := ho.2.1
  have hodd : 2 < p := by have := ho.2.2.2.1;omega
  obtain ⟨s,hs⟩ := hpeak
  apply twin_levels
  intro j
  let U := (univ.erase (0 : ZMod p)).filter fun u => j < excess X Y 1 c u
  let V := Bᶜ.filter fun v => j < weight 1 c X.card (hits X Y v)
  have hu : (0 : ZMod p) ∉ U := fun h₀ => (mem_erase.mp (mem_filter.mp h₀).1).1 rfl
  have hdis : Disjoint B V := disjoint_left.mpr fun _ hb hv =>
    mem_compl.mp (mem_filter.mp hv).1 hb
  have hsub : B + insert 0 U ⊆ B ∪ V := by
    intro z hz
    obtain ⟨t,ht,u,hu',rfl⟩ := mem_add.mp hz
    rcases mem_insert.mp hu' with rfl | hu'
    · exact mem_union_left _ (by simpa)
    by_cases hv : t + u ∈ B
    · exact mem_union_left _ hv
    exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hv,
      lt_of_lt_of_le (mem_filter.mp hu').2 (weight_shift (r := 1) h c ht u)⟩)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hle
  have h0 := card_insert_of_notMem hu
  change U.card + (if _ then _ else _) + (if _ then _ else _) ≤ V.card
  have hwa := weight_decreasing 1 c X.card ha
  split
  · rename_i hcut
    have hR : Disjoint (B ∪ V) R := by
      rw [disjoint_left]
      intro z hz hr
      rcases mem_union.mp hz with hm|hm
      · exact mem_compl.mp (hr₂ hr) hm
      · exact (mem_filter.mp hm).2.not_ge ((weight_decreasing _ _ _ (hr₃ z hr)).trans hcut.1)
    have hcap := card_le_univ ((B ∪ V) ∪ R)
    rw [card_union_of_disjoint hR,card_union_of_disjoint hdis,ZMod.card] at hcap
    split
    · rename_i h₁
      have hv : below (hits X Y) e ⊆ B ∪ V := by
        intro v hv
        by_cases hmem : v ∈ B
        · exact mem_union_left _ hmem
        exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hmem,
          h₁.2.trans_le (weight_decreasing _ _ _ (mem_below.mp hv))⟩)
      have hsize := card_le_card hv
      rw [card_union_of_disjoint hdis] at hsize
      by_cases hh : 3 ≤ U.card
      · have := (wide_growth hp ho hn (Q := insert 0 U) (by omega)).trans hle
        omega
      · omega
    · by_cases hh : U.card = 0
      · have hpv : P ⊆ V := fun u hu => mem_filter.mpr ⟨hp₂ hu,
          hcut.2.trans_le (weight_decreasing 1 c X.card (hp₃ u hu))⟩
        have := hp₁.trans (card_le_card hpv)
        omega
      have hev : U.card % 2 = 0 := by
        apply symmetric_even hp hodd U hu
        intro u hu'
        obtain ⟨hm,hl⟩ := mem_filter.mp hu'
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hm).1,mem_univ _⟩,
          by rwa [excess_symmetric]⟩
      have := (strong_growth hp ho (by omega) (Q := insert 0 U) (by omega)).trans hle
      omega
  · have hmiss : s ∉ B ∪ V := by
      intro hm
      rcases mem_union.mp hm with hm|hm
      · have h₁ : hits X Y s ≤ 1 := h s hm
        omega
      · have hlt := (mem_filter.mp hm).2
        simp [hs,weight] at hlt
    have hlt := card_lt_card (show B ∪ V ⊂ univ from
      ⟨subset_univ _,fun h => hmiss (h (mem_univ s))⟩)
    rw [card_union_of_disjoint hdis,card_univ,ZMod.card] at hlt
    have hcd := (ZMod.cauchy_davenport hp hb (insert_nonempty 0 U)).trans hle
    split <;> omega

theorem twin_bonus (hp : p.Prime) (ho : Obstruction A B T) (hn : 65 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card + Y.card + B.card = p+4) (h : Avoids X B Y)
    (hc : 1 < c) (hpeak : ∃ z, hits X Y z = c) (hmax : ∀ z, hits X Y z ≤ c)
    (P R : Finset (ZMod p)) (ha : a ≤ e)
    (hp₁ : 2 ≤ P.card) (hp₂ : P ⊆ Bᶜ) (hp₃ : ∀ u ∈ P, hits X Y u ≤ a)
    (he' : B.card+5 ≤ (below (hits X Y) e).card)
    (hr₁ : 4 ≤ R.card) (hr₂ : R ⊆ Bᶜ) (hr₃ : ∀ u ∈ R, b ≤ hits X Y u) :
    2 * (weight 1 c X.card a - weight 1 c X.card b) +
      (weight 1 c X.card e - weight 1 c X.card b) + X.card + 4*c +
      (X.card-B.card)*c ≤ B.card*X.card := by
  have hsmall : c ≤ X.card := by
    obtain ⟨z,rfl⟩ := hpeak
    exact hits_le _ _ _
  let L := Y.card+1-c
  have hl : L+c = Y.card+1 := by unfold L;omega
  have hg := wide_extra hp ho hn h hc hpeak P R ha hp₁ hp₂ hp₃ he' hr₁ hr₂ hr₃
  rw [Nat.add_assoc] at hg
  have hupper := moment_with_gain (B := B) hl hg
  have hw := weight_sum 1 hmax hsmall
  have hwB := weight_on_rows (r := 1) h hc.le
  rw [one_mul] at hwB
  rw [← sum_add_sum_compl B (fun v => weight 1 c X.card (hits X Y v))] at hw
  apply bonus_numeric hx hy hsmall he hl
  omega

end Ouyang
