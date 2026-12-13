module

public import Ouyang.RangeTests

/-! Merkezlenmiş kübik sınırın, yalnızca ilk kayıp bilindiğinde uygulanması. -/
@[expose] public section
namespace Ouyang
open Finset
variable {p s b c k q : ℕ} [NeZero p] {X B Y : Finset (ZMod p)}

def pivot (p x s : ℕ) (w : ℤ) := -((apex p x-(p : ℤ)*s+w+1)/2)

theorem pivot_le (p x s : ℕ) (w : ℤ) :
    apex p x-(p : ℤ)*s+2*pivot p x s w ≤ -w := by
  unfold pivot
  omega

def possibleCube (m : Params) (s : ℕ) : Bool :=
  let w := (m.p : ℤ)*highB m s-(m.x : ℤ)*m.y
  let h := (m.p : ℤ)*m.x-(m.x : ℤ)*m.y
  let l := (m.p : ℤ)-(m.x : ℤ)*m.y
  if 3 ≤ m.k ∧ 0 ≤ w ∧ l ≤ 0 then
    decide (2*(m.n : ℤ)*((w-l)*l^2) ≤
      m.p*(upperTerm m.p m.x s (pivot m.p m.x s w)+
        upperTerm m.p m.y s (pivot m.p m.y s w))+2*m.q*((h-w)*h^2))
  else true

theorem Profile.possible_cube (hp : Profile X B Y s b c q k) :
    possibleCube (paramsOf X B Y q k) s := by
  let m := paramsOf X B Y q k
  let w := (p : ℤ)*highB m s-(X.card : ℤ)*Y.card
  let h := (p : ℤ)*X.card-(X.card : ℤ)*Y.card
  let l := (p : ℤ)-(X.card : ℤ)*Y.card
  simp only [possibleCube]
  split
  · rename_i ht
    have hw : 0 ≤ w := ht.2.1
    have hl : l ≤ 0 := ht.2.2
    have hwh : w ≤ h := by
      have ht : highB m s ≤ X.card := min_le_left _ _
      exact sub_le_sub (by exact_mod_cast Nat.mul_le_mul_left p ht) le_rfl
    have hmax (u : ZMod p) : deviation X Y u ≤ h :=
      sub_le_sub (by exact_mod_cast Nat.mul_le_mul_left p (hits_le X Y u)) le_rfl
    have hb (u) (hu : u ∈ B) : deviation X Y u ≤ l := by
      have ha : hits X Y u ≤ 1 := hp.avoid u hu
      have ht : (p : ℤ)*hits X Y u ≤ (p : ℤ)*1 := by exact_mod_cast Nat.mul_le_mul_left p ha
      unfold deviation l;omega
    have hr (u) (hu : w < deviation X Y u) : u ∈ atLeast X Y (b+1) := by
      rw [mem_atLeast]
      by_contra! hlt
      have ht : (p : ℤ)*hits X Y u ≤ (p : ℤ)*highB m s := by
        exact_mod_cast Nat.mul_le_mul_left p ((show hits X Y u ≤ b by omega).trans hp.high_b)
      unfold w deviation at hu;omega
    have hc := cubic_bound (X := X) (Y := Y) (z := 0)
      (fun d hd => (hp.bound d hd).1) (fun d hd => (hp.bound d hd).2)
      hl (hl.trans hw) (by omega : 2*(0:ℤ) ≤ w+h) hwh hmax hb hr
      (pivot p X.card s w) (pivot p Y.card s w) (by omega)
      (by simpa using pivot_le p X.card s w) (by simpa using pivot_le p Y.card s w)
    simp only [sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hc
    have hq : (2 : ℤ)*(atLeast X Y (b+1)).card ≤ 2*(q : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 hp.next
    have hq' := mul_le_mul_of_nonneg_right hq (mul_nonneg (sub_nonneg.mpr hwh) (sq_nonneg h))
    rw [decide_eq_true_eq]
    exact hc.trans (add_le_add le_rfl hq')
  rfl

end Ouyang
