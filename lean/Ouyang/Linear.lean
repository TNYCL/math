module

public import Ouyang.Moment
public import Ouyang.Parity

/-!
A linear size bound for all primes. Calculations avoid subtraction on natural numbers and
require no external search data.
-/
public section

namespace Ouyang
open Finset
open scoped Pointwise

variable {p n x y c L : ℕ} {A B T : Finset (ZMod p)} {f : ZMod p → ZMod p}

theorem maximum_bound (hn : 4 ≤ n) (hs : n ≤ x) (ht : x ≤ y)
    (he : x + y + n = p + 4) (hmax : x * y + n * c ≤ n + p * c) :
    x + 2 ≤ 2 * c := by
  by_contra! hle
  have ht₁ := Nat.mul_le_mul_left x ht
  have hx : x + y ≥ 4 := by omega
  have hm : 2 * c ≤ x + 1 := by omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hx
  nlinarith [Nat.mul_le_mul_left a hm, congrArg (fun k => k * c) he,
    congrArg (fun k => k * c) ha, congrArg (fun k => k * x) ha]

private theorem cancel_moment (he : x + y + n = p + 4) (hL : L + c = y + 1)
    (h : x * L + (c + x + 1) * (x * y) + n * (c * (x + 1)) ≤
      x * y + x * x * L + p * (c * (x + 1)) + n * (c + x)) :
    x + 4 * c + x * c + x * y + x * c ≤ n * x + n * c + x * x + y * c := by
  nlinarith [congrArg (fun k => k * (c * (x + 1))) he,
    congrArg (fun k => x * x * k) hL, congrArg (fun k => x * k) hL]

private theorem finish_linear (hn : 4 ≤ n) (hs : n ≤ x) (ht : x ≤ y)
    (hc : c ≤ x) (hmax : x + 2 ≤ 2 * c)
    (hm : x + 4 * c + x * c + x * y + x * c ≤ n * x + n * c + x * x + y * c) :
    x + 8 ≤ 3 * n := by
  have he : x + 4 * c + x * c ≤ n * x + n * c := by
    nlinarith [Nat.sub_mul y x x, Nat.sub_mul y x c,
      Nat.mul_le_mul_left (y - x) hc, congrArg (fun k => k * x) (Nat.sub_add_cancel ht),
      congrArg (fun k => k * c) (Nat.sub_add_cancel ht)]
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hs
  have h₂ : 8 * x + x * x + 8 ≤ 3 * n * x + 2 * n := by
    nlinarith [Nat.mul_le_mul_left (a + 4) hmax, congrArg (fun k => k * c) ha,
      congrArg (fun k => k * x) ha]
  by_contra! hbad
  nlinarith [Nat.mul_le_mul_right x (show 3 * n ≤ x + 7 by omega)]

variable [NeZero p]

theorem max_hits_bound {r : ℕ} (h : ∀ b ∈ B, hits A T b ≤ r) (hmax : ∀ b, hits A T b ≤ c) :
    A.card * T.card + B.card * c ≤ B.card*r + p * c := by
  have h₁ : (∑ b ∈ B, hits A T b) ≤ B.card*r := by
    simpa using sum_le_sum (s := B) (g := fun _ => r)
      (show ∀ b ∈ B, hits A T b ≤ r from h)
  have h₂ : (∑ b ∈ Bᶜ, hits A T b) ≤ Bᶜ.card * c := by
    simpa using sum_le_sum (s := Bᶜ) (fun b _ => hmax b)
  have htotal := hits_sum A T
  rw [← sum_add_sum_compl B] at htotal
  have hsum : B.card + Bᶜ.card = p := by
    rw [Nat.add_comm, card_compl_add_card, ZMod.card]
  have hmul := congrArg (fun z => z * c) hsum
  rw [add_mul] at hmul
  omega

/--
With at most one hit on each row in B, the largest intersection c satisfies two inequalities.
Together they bound the smaller size.
-/
theorem moment_condition (hp : p.Prime) (hn : 4 ≤ B.card)
    (hs : B.card ≤ A.card) (ht : A.card ≤ T.card)
    (he : A.card + T.card + B.card = p + 4) (h : Avoids A B T) :
    ∃ c : ℕ, c ≤ A.card ∧ A.card + 2 ≤ 2 * c ∧
      A.card * T.card + B.card * c ≤ B.card + p * c ∧
      A.card + 4*c + A.card*c + A.card*T.card + A.card*c ≤
        B.card*A.card + B.card*c + A.card*A.card + T.card*c := by
  obtain ⟨s, _, hsm⟩ := exists_max_image univ (hits A T) univ_nonempty
  let c := hits A T s
  have hmax (b) : hits A T b ≤ c := hsm b (mem_univ _)
  have hbound := max_hits_bound (r := 1) h hmax
  rw [mul_one] at hbound
  have hhalf := maximum_bound hn hs ht he hbound
  have hc : c ≤ A.card := hits_le A T s
  have hc' : 1 < c := by omega
  obtain ⟨L, hL⟩ := Nat.exists_eq_add_of_le (show c ≤ T.card + 1 by omega)
  have hL' : L + c = T.card + 1 := by omega
  have hupper := moment_upper (r := 1) hp (card_pos.mp (by omega)) h hc' ⟨s, rfl⟩ hL'
  have hw := weight_sum 1 hmax hc
  have hwB := weight_on_rows (r := 1) h hc'.le
  rw [one_mul] at hwB
  rw [← sum_add_sum_compl B (fun v => weight 1 c A.card (hits A T v))] at hw
  exact ⟨c, hc, hhalf, hbound, cancel_moment he hL' (by omega)⟩

theorem linear_side (hp : p.Prime) (hn : 4 ≤ B.card)
    (hs : B.card ≤ A.card) (ht : A.card ≤ T.card)
    (he : A.card + T.card + B.card = p + 4) (h : Avoids A B T) :
    A.card + 8 ≤ 3 * B.card := by
  obtain ⟨_, hc, hmax, _, hm⟩ := moment_condition hp hn hs ht he h
  exact finish_linear hn hs ht hc hmax hm

omit [NeZero p] in
theorem linear_obstruction (hp : p.Prime) (hn : 4 ≤ B.card) (ho : Obstruction A B T) :
    min A.card T.card + 8 ≤ 3 * B.card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨_, _, hs, hcap, he, h⟩ := ho
  by_cases ht : A.card ≤ T.card
  · rw [min_eq_left ht]
    exact linear_side hp hn hs ht (by omega) h
  · have hlin := linear_side hp hn (A := -T) (T := -A)
      (by rw [card_neg]; omega) (by rw [card_neg, card_neg]; omega)
      (by rw [card_neg, card_neg]; omega) (avoids_dual h)
    rw [card_neg] at hlin
    omega

omit [NeZero p] in
/-- Conjecture 1.13 holds if min(|A|,p+4-|A|-|B|) exceeds 3|B|−8. -/
theorem linear_bound (hp : p.Prime) (hb : B.Nonempty) (hs : B.card ≤ A.card)
    (hcap : A.card + 2 * B.card ≤ p) (hf : ValidMap A B f)
    (hwide : 3 * B.card < min A.card (p + 4 - A.card - B.card) + 8) :
    LowerBound A B f := by
  by_cases hsmall : B.card ≤ 3
  · exact at_most_three_rows hp hb hs hcap hf hsmall
  by_contra hbad
  obtain ⟨T, ht⟩ := obstruction_of_failure hp (card_pos.mp (by omega)) hb hs hcap hbad
  have hl := linear_obstruction hp (by omega) ht
  have he := ht.2.2.2.2.1
  omega

end Ouyang
