module

public import Ouyang.SparseAtom

/-! Use the size of a smallest partner to improve the growth bound. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p t : ℕ} {B Q : Finset (ZMod p)}

def PairGrowth (B : Finset (ZMod p)) (t : ℕ) : Prop :=
  ∀ U : Finset (ZMod p), 2 ≤ U.card → min (p-1) (B.card+U.card+t) ≤ (B+U).card

theorem PairGrowth.expand (h : PairGrowth B (t+1)) : Expansion B 1 (t+2) := by
  intro V hv
  have := h V (by omega)
  omega

theorem boost (hp : p.Prime) (hb : B.Nonempty)
    (hbase : PairGrowth B t) (hroom : B.card+3*t+7 ≤ p) (ht : t ≤ 2)
    (hno : ∀ d : ZMod p, d ≠ 0 → t+3 ≤ loss B B d)
    (hex : (2*B.card)^2 < p ∨ ∀ d : ZMod p, d ≠ 0 → t+4 ≤ loss B B d) :
    PairGrowth B (t+1) := by
  intro Q hQ
  by_contra! h
  obtain ⟨V,hv,hmin⟩ := small_partner
    (show Partner B Q t from ⟨hQ,by omega,by omega⟩)
  have hsize := partner_size hp hb hv hmin
  have hv3 : V.card ≤ 3 := by
    by_contra! hlt
    have := sparse_partner_size hp hb hv hmin hbase hlt (by omega)
    omega
  have ⟨h₂,hg,hcap⟩ := hv
  obtain ⟨u,hu,v,hv',hne⟩ := one_lt_card.mp h₂
  have hsub : ({u,v} : Finset (ZMod p)) ⊆ V := by simp [insert_subset_iff,hu,hv']
  have hle := card_le_card (Finset.add_subset_add_left (s := B) hsub)
  rw [card_pair_growth] at hle
  have := hno _ (sub_ne_zero.mpr hne)
  rcases hex with he|he
  · have hne : V.Nonempty := card_pos.mp (by omega)
    have hpow := Nat.pow_le_pow_right (show 0 < 2*B.card by have := hb.card_pos; omega)
      (show V.card-1 ≤ 2 by omega)
    have hr := short_rectifiable hp hb hne (hpow.trans_lt he)
    obtain ⟨v,hm,hl⟩ := sum_shrinks hr hb hne
    have := card_erase_of_mem hm
    have := hmin (V.erase v) ⟨by omega,by omega,by omega⟩
    omega
  · have := he _ (sub_ne_zero.mpr hne)
    omega

theorem growth_three (hp : p.Prime) (hb : B.Nonempty) (hroom : B.card+10 ≤ p)
    (hno : ∀ d : ZMod p, d ≠ 0 → 4 ≤ loss B B d)
    (hex : (2*B.card)^2 < p ∨ ∀ d : ZMod p, d ≠ 0 → 5 ≤ loss B B d) :
    PairGrowth B 2 := by
  have hg : PairGrowth B 1 := fun _ hq => growth_of_no_direction (t := 0) hp hb hq hno
  exact boost (t := 1) hp hb hg hroom (by decide) hno hex

theorem growth_four (hp : p.Prime) (hb : B.Nonempty) (hroom : B.card+13 ≤ p)
    (hno : ∀ d : ZMod p, d ≠ 0 → 5 ≤ loss B B d)
    (hex : (2*B.card)^2 < p ∨ ∀ d : ZMod p, d ≠ 0 → 6 ≤ loss B B d) :
    PairGrowth B 3 := by
  have hg := growth_three hp hb (by omega) (fun d hd => (show 4 ≤ 5 by decide).trans (hno d hd))
    (Or.inr hno)
  exact boost (t := 2) hp hb hg hroom (by decide) hno hex

end Ouyang
