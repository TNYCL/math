module

public import Ouyang.Growth
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
A uniform sufficient condition. With n rows and smaller side greater than (n − 2)² the shift
layers exceed their allowed total.
-/

public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B T : Finset (ZMod p)} {f : ZMod p → ZMod p}

/-- Sum over full blocks of length k. The first k blocks do not reach the cap p. -/
private theorem block_count (k : ℕ) (hk : 0 < k) (hp : 2 * (k * k) + k ≤ p)
    (j : ℕ) (hj : j ≤ k) :
    (∑ i ∈ range (j * k), min p (k + 2 + (i / k) * (2 * k + 2))) =
      j * k * (j * (k + 1) + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hprev := ih (by omega)
    rw [Nat.succ_mul, sum_range_add, hprev]
    have hmax : k + 2 + j * (2 * k + 2) ≤ p := by
      have hmul := Nat.mul_le_mul_right (2 * k + 2) hj
      nlinarith
    have hconst (i) (hi : i ∈ range k) :
        min p (k + 2 + ((j * k + i) / k) * (2 * k + 2)) =
        k + 2 + j * (2 * k + 2) := by
      rw [add_comm (j * k) i, Nat.add_mul_div_right i j hk, Nat.div_eq_of_lt (mem_range.mp hi),
          zero_add, min_eq_right hmax]
    rw [sum_const_nat hconst, card_range]
    ring

/-- Every term after the first k² terms provides the required growth. -/
private theorem long_count (k y : ℕ) (hk : 0 < k) (hy : k * k ≤ y)
    (hp : 2 * y + k ≤ p) :
    y * (y + k + 1) ≤
      ∑ i ∈ range y, min p (k + 2 + (i / k) * (2 * k + 2)) := by
  induction y, hy using Nat.le_induction with
  | base =>
    rw [block_count k hk hp k le_rfl]
    exact le_of_eq (by ring)
  | succ y hy ih =>
    have hprev := ih (by omega)
    have hq : k ≤ y / k := (Nat.le_div_iff_mul_le hk).mpr hy
    have hr := Nat.mod_lt y hk
    have hd := Nat.div_add_mod y k
    have hterm : 2 * y + k + 2 ≤ min p (k + 2 + (y / k) * (2 * k + 2)) := by
      apply le_min
      · omega
      · nlinarith
    rw [sum_range_succ, show (y + 1) * (y + 1 + k + 1) =
        y * (y + k + 1) + (2 * y + k + 2) by ring]
    exact Nat.add_le_add hprev hterm

private theorem square_side (hp : p.Prime) (ha : B.card ≤ A.card)
    (hb : B.Nonempty) (hn : 3 ≤ B.card) (hs : A.card ≤ T.card)
    (hm : A.card + B.card + T.card = p + 4)
    (h : Avoids A B T) : A.card ≤ (B.card - 2) * (B.card - 2) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let k := B.card - 2
  let y := A.card - 1
  have hk : 0 < k := by unfold k; omega
  have he : B.card = k + 2 := by unfold k; omega
  have hy : A.card = y + 1 := by unfold y; omega
  have hcard : Tᶜ.card + 1 = y + k := by rw [card_compl, ZMod.card]; omega
  have hdiff : 2 * k + 2 + 1 ≤ (B + (-B)).card := by
    have hcd := ZMod.cauchy_davenport hp hb hb.neg
    rw [card_neg] at hcd
    omega
  by_contra! hbad
  have hsq : k * k ≤ y := by unfold k y; omega
  have ht := layer_test hp (step := k) hb (obstruction_layer h) (by omega) hdiff
  rw [he] at ht
  have hlow := long_count (p := p) k y hk hsq (by omega)
  have han := hlow.trans ht
  rw [hy] at han
  have eq : (y + 1) * (Tᶜ.card + 1) = (y + 1) * (y + k) := by rw [hcard]
  nlinarith

/-- In every obstruction at least one side is small relative to the number of rows. -/
theorem square_obstruction (hp : p.Prime) (h : Obstruction A B T) :
    min A.card T.card ≤ (B.card - 2) * (B.card - 2) := by
  have ⟨_, hb, hsize, hcap, htotal, hav⟩ := h
  have hn : 3 ≤ B.card := by
    by_contra! hsmall
    obtain ⟨f, hf, hfail⟩ := failure_of_obstruction hp h
    exact hfail (at_most_three_rows hp hb hsize hcap hf (by omega))
  by_cases hs : A.card ≤ T.card
  · rw [min_eq_left hs]
    exact square_side hp hsize hb hn hs htotal hav
  · rw [min_eq_right (by omega : T.card ≤ A.card)]
    have hd := square_side hp (A := -T) (T := -A) (by rw [card_neg]; omega) hb hn
      (by rw [card_neg, card_neg]; omega) (by rw [card_neg, card_neg]; omega) (avoids_dual hav)
    simpa using hd

/-- A two-sided size criterion independent of an absolute bound on the prime. -/
theorem square_bound (hp : p.Prime) (hb : B.Nonempty) (hsize : B.card ≤ A.card)
    (hcap : A.card + 2 * B.card ≤ p)
    (hlarge : (B.card - 2) * (B.card - 2) <
      min A.card (p + 4 - A.card - B.card)) : LowerBound A B f := by
  by_contra hbad
  obtain ⟨T, ht⟩ := obstruction_of_failure hp (card_pos.mp (hb.card_pos.trans_le hsize))
    hb hsize hcap hbad
  have hi := square_obstruction hp ht
  have hm := ht.2.2.2.2.1
  omega

end Ouyang
