module

public import Ouyang.Minimum

/-! Az eşleşme yerine çok sayıda korunan toplam üzerinden ikinci moment. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p c h k q a l : ℕ} {D X B : Finset (ZMod p)}

def denseWeight (l w : ℕ) := w*(w+l)

theorem dense_mono (l : ℕ) {a b : ℕ} (hab : a ≤ b) :
    denseWeight l a ≤ denseWeight l b := Nat.mul_le_mul hab (by omega)

theorem dense_shift (hh : X.card + l = D.card + h)
    (hd : ∀ v ∈ B, X.card ≤ hits D X v + h) {v} (hv : v ∈ B) (u : ZMod p) :
    excess D X h X.card u ≤ denseWeight l (hits D X (v+u)) := by
  have hm := hd v hv
  have hh' := hits_shift D X (v+u) (-u)
  rw [add_assoc,add_neg_cancel,add_zero,loss_self_neg,loss_self_neg] at hh'
  have hc := hits_loss D D u
  exact Nat.mul_le_mul (by omega) (by omega)

theorem excess_flip (D X : Finset (ZMod p)) (h c : ℕ) (d : ZMod p) :
    excess D X h c (-d) = excess D X h c d := by
  have he := hits_loss D D d
  have he' := hits_loss D D (-d)
  rw [loss_self_neg] at he'
  rw [excess,excess,loss_self_neg,show hits D D (-d) = hits D D d by omega]

variable [NeZero p]

/-- Pozitif ağırlığa sahip sıfır dışı her fark X'te en az h+1 kez gerçekleşir. -/
theorem active_differences (X D : Finset (ZMod p)) (h j : ℕ) :
    ((univ.erase (0 : ZMod p)).filter fun u => j < excess D X h X.card u).card*(h+1) +
      X.card ≤ X.card * X.card := by
  let U := (univ.erase (0 : ZMod p)).filter fun u => j < excess D X h X.card u
  have hmany (u) (hu : u ∈ U) : h+1 ≤ hits X X u := by
    have hpos := (mem_filter.mp hu).2
    have := hits_loss X X u
    by_contra! hbad
    rw [excess,Nat.sub_eq_zero_of_le (by omega),zero_mul] at hpos
    omega
  have hi : U.card*(h+1) ≤ ∑ u ∈ U, hits X X u := by simpa using sum_le_sum hmany
  have hle := hi.trans (sum_le_sum_of_subset (show U ⊆ univ.erase 0 from filter_subset _ _))
  have he := hits_sum X X
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)),hits_zero] at he
  change U.card*(h+1) + X.card ≤ _
  omega

theorem dense_gain (hp : p.Prime) (hodd : 2 < p)
    (hh : X.card + l = D.card + h) (hd : ∀ v ∈ B, X.card ≤ hits D X v + h)
    (hg : Expansion B q k)
    (hroom : X.card * X.card < X.card + (p+1-B.card-k-q)*(h+1))
    (P : Finset (ZMod p)) (hsize : k ≤ P.card) (hpv : P ⊆ Bᶜ)
    (hlow : ∀ u ∈ P, a ≤ hits D X u) :
    (∑ u ∈ (univ : Finset (ZMod p)).erase 0, excess D X h X.card u)
      + k*denseWeight l a ≤ ∑ v ∈ Bᶜ, denseWeight l (hits D X v) := by
  let E := excess D X h X.card
  let F := fun v => denseWeight l (hits D X v)
  have step (j : ℕ) : ((univ.erase (0 : ZMod p)).filter fun u => j < E u).card +
      (if j < denseWeight l a then k else 0) ≤ (Bᶜ.filter fun v => j < F v).card := by
    let U := (univ.erase (0 : ZMod p)).filter fun u => j < E u
    let V := Bᶜ.filter fun v => j < F v
    change U.card + (if _ then _ else _) ≤ V.card
    by_cases h₀ : U.card=0
    · split
      · rename_i hlt
        have hsub : P ⊆ V := fun u hu => mem_filter.mpr
          ⟨hpv hu,hlt.trans_le (dense_mono l (hlow u hu))⟩
        have := card_le_card hsub
        omega
      · omega
    have hu : (0 : ZMod p) ∉ U := fun h₀ => (mem_erase.mp (mem_filter.mp h₀).1).1 rfl
    have hev : U.card % 2 = 0 := by
      apply symmetric_even hp hodd U hu
      intro u hu'
      obtain ⟨hm,hl⟩ := mem_filter.mp hu'
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hm).1,mem_univ _⟩,
        by unfold E;rw [excess_flip];exact hl⟩
    have hdis : Disjoint B V := disjoint_left.mpr fun _ hb hv =>
      mem_compl.mp (mem_filter.mp hv).1 hb
    have hsub : B + insert 0 U ⊆ B ∪ V := by
      intro z hz
      obtain ⟨v,hv,u,hu',rfl⟩ := mem_add.mp hz
      rcases mem_insert.mp hu' with rfl | hu'
      · exact mem_union_left _ (by simpa)
      by_cases hw : v+u ∈ B
      · exact mem_union_left _ hw
      exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hw,
        lt_of_lt_of_le (mem_filter.mp hu').2 (dense_shift hh hd hv u)⟩)
    have hi := card_insert_of_notMem hu
    have hle := (hg _ (by omega)).trans (card_le_card hsub)
    rw [card_union_of_disjoint hdis] at hle
    have hm : U.card*(h+1)+X.card ≤ X.card*X.card := active_differences X D h j
    have hk : U.card < p+1-B.card-k-q := by
      by_contra! hb
      have := Nat.mul_le_mul_right (h+1) hb
      omega
    split <;> omega
  let M := (∑ u ∈ univ.erase (0 : ZMod p), E u) + (∑ v ∈ Bᶜ, F v) + denseWeight l a
  have ht := sum_le_sum (s := range M) (fun j _ => step j)
  rw [sum_add_distrib,sum_levels _ E (by unfold M;omega),sum_levels _ F (by unfold M;omega),
    ← sum_filter,show (range M).filter (fun j => j < denseWeight l a) = range (denseWeight l a) by
      ext j;simp only [mem_filter,mem_range];unfold M;omega,
    sum_const,smul_eq_mul,card_range,Nat.mul_comm _ k] at ht
  exact ht

theorem dense_bound (hp : p.Prime) (hodd : 2 < p) (hh : X.card + l = D.card + h)
    (hd : ∀ v ∈ B, X.card ≤ hits D X v + h)
    (hg : Expansion B q k)
    (hroom : X.card * X.card < X.card + (p+1-B.card-k-q)*(h+1))
    (P : Finset (ZMod p)) (hsize : k ≤ P.card) (hpv : P ⊆ Bᶜ)
    (hlow : ∀ u ∈ P, a ≤ hits D X u) :
    D.card*h + k*denseWeight l a + B.card*((X.card-h)*D.card) ≤
      D.card*X.card + D.card*D.card*h + l*(D.card*X.card) := by
  have hg' := dense_gain hp hodd hh hd hg hroom P hsize hpv hlow
  have hpoint (v) (hv : v ∈ B) : (X.card-h)*D.card ≤ denseWeight l (hits D X v) :=
    Nat.mul_le_mul (by have := hd v hv;omega) (by have := hd v hv;omega)
  have hlo : B.card*((X.card-h)*D.card) ≤ ∑ v ∈ B, denseWeight l (hits D X v) := by
    simpa using sum_le_sum hpoint
  have hle : (∑ v : ZMod p, hits D X v * hits D X v) + D.card*h + k*denseWeight l a ≤
      D.card*X.card + D.card*D.card*h + ∑ v ∈ Bᶜ, denseWeight l (hits D X v) := by
    rw [hits_energy]
    have hdom (u : ZMod p) :
        hits D D u * hits X X u ≤ hits D D u*h + excess D X h X.card u := by
      unfold excess
      rw [Nat.mul_comm _ (hits D D u), ← Nat.left_distrib]
      have := hits_loss X X u
      exact Nat.mul_le_mul_left _ (by omega)
    have hu := sum_le_sum (s := univ.erase (0 : ZMod p)) (fun u _ => hdom u)
    rw [sum_add_distrib] at hu
    have he : (∑ u : ZMod p, hits D D u*h) = D.card*D.card*h := by rw [← sum_mul,hits_sum]
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), hits_zero] at he ⊢
    rw [hits_zero]
    omega
  have heq : (∑ v : ZMod p, denseWeight l (hits D X v)) =
      (∑ v : ZMod p, hits D X v*hits D X v) + l*(D.card*X.card) := by
    simp_rw [denseWeight,mul_add]
    rw [sum_add_distrib,← sum_mul,hits_sum,mul_comm _ l]
  rw [← sum_add_sum_compl B] at heq
  omega

end Ouyang
