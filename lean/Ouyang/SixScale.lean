module

public import Ouyang.FourAtom

/-! Order differences with denominators at most three on a common scale of sixths. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p k : ℕ} {B Q : Finset (ZMod p)} {a b d e : ZMod p}

theorem self_loss_add (B : Finset (ZMod p)) (a b : ZMod p) :
    loss B B (a+b) ≤ loss B B a + loss B B b := by
  have := loss_three B B a b 0
  rw [neg_zero,add_zero,loss_zero] at this
  omega

theorem self_loss_nat (B : Finset (ZMod p)) (a : ZMod p) (m : ℕ) :
    loss B B (m*a) ≤ m*loss B B a := by
  induction m with
  | zero => simp [loss_zero]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
    exact (self_loss_add B _ _).trans (Nat.add_le_add_right ih _)

theorem self_loss_int (B : Finset (ZMod p)) (a : ZMod p) (m : ℤ) :
    loss B B (m*a) ≤ m.natAbs*loss B B a := by
  by_cases h : 0 ≤ m
  · have he : m = (m.natAbs : ℤ) := by omega
    exact (show loss B B (m*a) = loss B B (m.natAbs*a) by
      rw [← Int.cast_natCast,← he]).trans_le (self_loss_nat B a _)
  · have he : -m = (m.natAbs : ℤ) := by omega
    exact (show loss B B (m*a) = loss B B (m.natAbs*a) by
      rw [← Int.cast_natCast,← he,Int.cast_neg,neg_mul,loss_self_neg]).trans_le (self_loss_nat B a _)

theorem reflect_small (hp : p.Prime) (hd : d ≠ 0) {m n : ℤ}
    (hl : (m-n).natAbs < p) (he : (m : ZMod p)*d = n*d) : m=n := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : ((m-n : ℤ) : ZMod p)=0 := by
    rw [Int.cast_sub,sub_eq_zero]
    exact mul_right_cancel₀ hd he
  apply sub_eq_zero.mp
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    (by simpa using hl)

/-- All differences have denominators drawn from one, two and three. -/
def Sixth (k : ℕ) (z : ℤ) : Prop :=
  z.natAbs ≤ 6*k ∧ (z%6=0 ∨ (z%3=0 ∧ z.natAbs ≤ 3*k) ∨ (z%2=0 ∧ z.natAbs ≤ 2*k))

theorem sixth_difference (hp : p.Prime) (hbig : 18*k < p) (hn : 3*k < B.card)
    (hc : B.card+3*k < p) (hd : d ≠ 0) (he : 6*e=d)
    (hs : loss B B d ≤ 3) (ha : loss B B a ≤ k) :
    ∃ z : ℤ, Sixth k z ∧ (z : ZMod p)*e = a := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h₀ : a = 0
  · exact ⟨0,⟨by simp,Or.inl rfl⟩,by simp [h₀]⟩
  have hk : 0 < k := by
    by_contra! hk
    have hcd := ZMod.cauchy_davenport hp (show B.Nonempty from card_pos.mp (by omega))
      (show ({a,0} : Finset (ZMod p)).Nonempty from ⟨_,mem_insert_self _ _⟩)
    rw [card_pair_growth,sub_zero,card_pair h₀] at hcd
    omega
  have hle := (Nat.mul_le_mul ha hs).trans_eq (Nat.mul_comm k 3)
  obtain ⟨i,j,_,hj,hi,hj',hij⟩ := short_relation (B := B) hp (by omega) hd h₀ (by omega) (by omega)
  rw [← he] at hij
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
      (hh (by simpa using h))
  have h3 : (3 : ZMod p) ≠ 0 := by
    have hh := (ZMod.natCast_eq_zero_iff 3 p).mp
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p))
      (hh (by simpa using h))
  have hj₁ : j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2 ∨ j = 3 ∨ j = -3 := by omega
  rcases hj₁ with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨6*i, by unfold Sixth; omega, ?_⟩
    push_cast at hij ⊢
    convert hij using 1 <;> ring
  · refine ⟨-6*i, by unfold Sixth; omega, ?_⟩
    push_cast at hij ⊢
    convert congrArg Neg.neg hij using 1 <;> ring
  · refine ⟨3*i, by unfold Sixth; omega, mul_left_cancel₀ h2 ?_⟩
    push_cast at hij ⊢
    convert hij using 1; ring
  · refine ⟨-3*i, by unfold Sixth; omega, mul_left_cancel₀ h2 ?_⟩
    push_cast at hij ⊢
    convert congrArg Neg.neg hij using 1 <;> ring
  · refine ⟨2*i, by unfold Sixth; omega, mul_left_cancel₀ h3 ?_⟩
    push_cast at hij ⊢
    convert hij using 1; ring
  · refine ⟨-2*i, by unfold Sixth; omega, mul_left_cancel₀ h3 ?_⟩
    push_cast at hij ⊢
    convert congrArg Neg.neg hij using 1 <;> ring

theorem sixth_lift (hp : p.Prime) (hbig : 18*k < p) (hn : 3*k < B.card)
    (hc : B.card+3*k < p) (hd : d ≠ 0) (he : 6*e=d)
    (hs : loss B B d ≤ 3) (hQ : Q.Nonempty)
    (hall : ∀ v ∈ Q, ∀ u ∈ Q, loss B B (v-u) ≤ k) :
    ∃ f : ZMod p → ℤ, ∀ v ∈ Q, ∀ u ∈ Q,
      Sixth k (f v-f u) ∧ ((f v-f u : ℤ) : ZMod p)*e = v-u := by
  classical
  have he' : e ≠ 0 := by intro h;apply hd;rw [← he,h,mul_zero]
  have hex (v) (hv : v ∈ Q) (u) (hu : u ∈ Q) :=
    sixth_difference hp hbig hn hc hd he hs (hall v hv u hu)
  obtain ⟨t,ht⟩ := hQ
  choose! f hf hfe using fun v hv => hex v hv t ht
  refine ⟨f,?_⟩
  intro v hv u hu
  have heq : ((f v-f u : ℤ) : ZMod p)*e = v-u := by
    rw [Int.cast_sub,sub_mul,hfe v hv,hfe u hu];abel
  obtain ⟨z,hz,hz'⟩ := hex v hv u hu
  have hl := (hf v hv).1
  have hr := (hf u hu).1
  have hez := reflect_small hp he' (m := f v-f u) (n := z)
    (by have := hz.1;omega) (heq.trans hz'.symm)
  exact ⟨hez.symm ▸ hz,heq⟩

end Ouyang
