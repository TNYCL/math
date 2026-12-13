module

public import Ouyang.Spread

/-! The extra term in the second moment arising from layer growth. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

theorem sum_levels {α : Type*} (P : Finset α) (w : α → ℕ) {M : ℕ}
    (hw : (∑ u ∈ P, w u) ≤ M) :
    (∑ j ∈ range M, (P.filter fun u => j < w u).card) = ∑ u ∈ P, w u := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  have hu' := (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hu).trans hw
  rw [← card_filter, show (range M).filter (fun j => j < w u) = range (w u) by
    ext j; simp only [mem_filter,mem_range]; omega,card_range]

private theorem weighted_levels {α : Type*} (U V : Finset α) (f g : α → ℕ) (k lo hi : ℕ)
    (h : ∀ j, (U.filter fun u => j < f u).card + (if lo ≤ j ∧ j < hi then k else 0) ≤
      (V.filter fun v => j < g v).card) :
    (∑ u ∈ U, f u) + k*(hi-lo) ≤ ∑ v ∈ V, g v := by
  let M := (∑ u ∈ U, f u) + (∑ v ∈ V, g v) + hi
  have ht := sum_le_sum (s := range M) (fun j _ => h j)
  rw [sum_add_distrib, sum_levels U f (by unfold M; omega),
      sum_levels V g (by unfold M; omega), ← sum_filter] at ht
  have he : (range M).filter (fun i => lo ≤ i ∧ i < hi) = Ico lo hi := by
    ext j
    simp only [mem_range,mem_filter,mem_Ico]
    unfold M
    omega
  rw [he,sum_const,smul_eq_mul,Nat.card_Ico,Nat.mul_comm _ k] at ht
  exact ht

variable {p c k q a b : ℕ} {B X Y : Finset (ZMod p)}

/--
Adding B to a set of size at least three yields k extra elements beyond the Cauchy–Davenport
bound.
-/
def Expansion (B : Finset (ZMod p)) (q k : ℕ) : Prop :=
  ∀ V : Finset (ZMod p), 3 ≤ V.card →
    min (p-q) (B.card+V.card+k-1) ≤ (B+V).card

theorem weight_decreasing (r c x : ℕ) {a b : ℕ} (h : a ≤ b) :
    weight r c x b ≤ weight r c x a := Nat.mul_le_mul (by omega) (by omega)

theorem excess_symmetric (X Y : Finset (ZMod p)) (c : ℕ) (d : ZMod p) :
    excess X Y 1 c (-d) = excess X Y 1 c d := by
  have h := hits_loss X X d
  have h' := hits_loss X X (-d)
  rw [loss_self_neg] at h'
  rw [excess, excess, loss_self_neg, show hits X X (-d) = hits X X d by omega]

variable [NeZero p]

theorem extra_weight (hp : p.Prime) (hodd : 2 < p) (hb : B.Nonempty)
    (h : Avoids X B Y) (hc : 1 < c) (hpeak : ∃ z, hits X Y z = c)
    (hg : Expansion B q k) (P R : Finset (ZMod p))
    (hp₁ : k ≤ P.card) (hp₂ : P ⊆ Bᶜ) (hp₃ : ∀ u ∈ P, hits X Y u ≤ a)
    (hr₁ : q+1 ≤ R.card) (hr₂ : R ⊆ Bᶜ) (hr₃ : ∀ u ∈ R, b ≤ hits X Y u) :
    (∑ u ∈ (univ : Finset (ZMod p)).erase 0, excess X Y 1 c u) +
      k * (weight 1 c X.card a - weight 1 c X.card b) ≤
      ∑ v ∈ Bᶜ, weight 1 c X.card (hits X Y v) := by
  obtain ⟨s,hs⟩ := hpeak
  apply weighted_levels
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
  change U.card + (if _ then _ else _) ≤ V.card
  split
  · rename_i hcut
    by_cases he : U.card = 0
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
    have hR : Disjoint (B ∪ V) R := by
      rw [disjoint_left]
      intro z hz hr
      rcases mem_union.mp hz with hm|hm
      · exact mem_compl.mp (hr₂ hr) hm
      · have hlt := (mem_filter.mp hm).2
        exact hlt.not_ge ((weight_decreasing _ _ _ (hr₃ z hr)).trans hcut.1)
    have hcap := card_le_univ ((B ∪ V) ∪ R)
    rw [card_union_of_disjoint hR,card_union_of_disjoint hdis,ZMod.card] at hcap
    have hstrong := (hg (insert 0 U) (by omega)).trans hle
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
    omega

omit [NeZero p] in
theorem bonus_numeric {x y n L gain : ℕ} (hx : n ≤ x) (hy : x ≤ y) (hc : c ≤ x)
    (he : x+y+n=p+4) (hl : L+c=y+1)
    (h : x * L + gain + (c+x+1) * (x*y) + n*(c*(x+1)) ≤
      x*y + x*x*L + p*(c*(x+1)) + n*(c+x)) :
    gain + x + 4*c + (x-n)*c ≤ n*x := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hy
  have hle : x*x+y*c ≤ x*y+x*c := by
    rw [hd]
    nlinarith [Nat.mul_le_mul_left d hc]
  nlinarith [congrArg (fun k => k*(c*(x+1))) he,congrArg (fun k => x*x*k) hl,
    congrArg (fun k => x*k) hl,congrArg (fun k => k*c) (Nat.sub_add_cancel hx)]

theorem bonus_bound (hp : p.Prime) (hodd : 2 < p) (hb : B.Nonempty)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card + Y.card + B.card = p+4) (h : Avoids X B Y)
    (hc : 1 < c) (hpeak : ∃ z, hits X Y z = c) (hmax : ∀ z, hits X Y z ≤ c)
    (hg : Expansion B q k) (P R : Finset (ZMod p))
    (hp₁ : k ≤ P.card) (hp₂ : P ⊆ Bᶜ) (hp₃ : ∀ u ∈ P, hits X Y u ≤ a)
    (hr₁ : q+1 ≤ R.card) (hr₂ : R ⊆ Bᶜ) (hr₃ : ∀ u ∈ R, b ≤ hits X Y u) :
    k * (weight 1 c X.card a - weight 1 c X.card b) + X.card + 4*c +
      (X.card-B.card)*c ≤ B.card*X.card := by
  have hsmall : c ≤ X.card := by
    obtain ⟨z,rfl⟩ := hpeak
    exact hits_le _ _ _
  let L := Y.card+1-c
  have hl : L+c = Y.card+1 := by unfold L; omega
  have hg' := extra_weight hp hodd hb h hc hpeak hg P R hp₁ hp₂ hp₃ hr₁ hr₂ hr₃
  have hupper := moment_with_gain (B := B) hl hg'
  have hw := weight_sum 1 hmax hsmall
  have hwB := weight_on_rows (r := 1) h hc.le
  rw [one_mul] at hwB
  rw [← sum_add_sum_compl B (fun v => weight 1 c X.card (hits X Y v))] at hw
  apply bonus_numeric hx hy hsmall he hl
  omega

/--
A lower bound for the difference between two weights. Expand each subtraction only on its valid
range.
-/
theorem weight_difference {x s t : ℕ} (hs : 1+s ≤ c) (ht : t ≤ c)
    (h : c ≤ x) (hst : s ≤ t) :
    (c-(1+s+t))*x ≤ weight 1 c x (1+s) - weight 1 c x (c-t) := by
  by_cases hsmall : c ≤ 1+s+t
  · rw [Nat.sub_eq_zero_of_le hsmall,zero_mul]
    omega
  have h₁ := weight_identity 1 hs h
  have h₂ := weight_identity 1 (Nat.sub_le c t) h
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 1+s+t ≤ c by omega)
  have h₃ : c-(1+s+t) = l := by omega
  have h₄ : c-t = 1+s+l := by omega
  rw [h₃]
  have hb : l*x + weight 1 c x (c-t) ≤ weight 1 c x (1+s) := by
    rw [h₄] at h₂ ⊢
    rw [hl] at h₁ h₂ ⊢
    nlinarith [Nat.mul_le_mul_left l hst]
  omega

end Ouyang
