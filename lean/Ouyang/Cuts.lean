module

public import Ouyang.Progression

/-!
Cut the cycle along an arithmetic progression. A missing sum in the first L columns, excluding
the endpoint, yields an ordering that includes the last column.
-/
@[expose] public section

namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B T : Finset (ZMod p)} {u d : ZMod p} {L h : ℕ}

/-- Term i of the progression with initial value u and step d. -/
def term (u d : ZMod p) (i : ℕ) := u + (i : ZMod p) * d

theorem term_inj (hp : p.Prime) (hd : d ≠ 0) {i j : ℕ} (hi : i < p) (hj : j < p)
    (he : term u d i = term u d j) : i = j := by
  let : Fact p.Prime := ⟨hp⟩
  have eq : (i : ZMod p) = (j : ZMod p) := mul_right_cancel₀ hd (add_left_cancel he)
  have := congrArg ZMod.val eq
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/--
Even when an endpoint lies at the cut, the local sums can be taken in the natural numbers.
-/
theorem rectifiable_of_cut (hp : p.Prime) (hd : d ≠ 0) (hlen : L < p)
    (hb : ∀ b ∈ B, ∃ i ≤ L, term u d i = b)
    (hgap : ∃ s, ∀ a ∈ A, ∀ i < L, a + term u d i ≠ s) : Rectifiable A B := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨s, hs⟩ := hgap
  let pos (z : ZMod p) := (z - s) * d⁻¹ - 1
  have small (a) (ha : a ∈ A) : (pos (a + u)).val + L < p := by
    let j := (s - (a + u)) * d⁻¹
    have hle : L ≤ j.val := by
      by_contra! hlt
      apply hs a ha j.val hlt
      rw [term, ZMod.natCast_zmod_val]
      unfold j
      rw [inv_mul_cancel_right₀ hd]
      abel
    have hval := ZMod.val_lt j
    by_cases hz : j = 0
    · rw [hz, ZMod.val_zero] at hle
      have := ZMod.val_lt (pos (a + u))
      omega
    let : NeZero j := ⟨hz⟩
    have he : pos (a + u) = -j - 1 := by
      unfold pos j
      rw [← neg_mul, neg_sub]
    have hsub : (1 : ZMod p).val ≤ (-j).val := by
      rw [ZMod.val_one, ZMod.val_neg_of_ne_zero]
      omega
    rw [he, ZMod.val_sub hsub, ZMod.val_one, ZMod.val_neg_of_ne_zero]
    omega
  refine ⟨fun z => (pos z).val, fun a => (pos (a + u)).val,
    fun b => ((b - u) * d⁻¹).val, ?_, ?_, ?_⟩
  · intro a c he
    have e : a + u - s = c + u - s :=
      mul_right_cancel₀ (inv_ne_zero hd) (sub_left_inj.mp (ZMod.val_injective p he))
    simpa using e
  · intro b c he
    have e : b - u = c - u := mul_right_cancel₀ (inv_ne_zero hd) (ZMod.val_injective p he)
    simpa using e
  · intro a ha b hb'
    have he : pos (a + b) = pos (a + u) + (b - u) * d⁻¹ := by
      unfold pos
      rw [show a + b - s = a + u - s + (b - u) by abel, add_mul]
      abel
    dsimp only
    rw [he]
    apply ZMod.val_add_of_lt
    obtain ⟨i, hi, rfl⟩ := hb b hb'
    rw [term, add_sub_cancel_left, mul_inv_cancel_right₀ hd, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hi.trans_lt hlen)]
    have := small a ha
    omega

end Ouyang
