module

public import Ouyang.Peaks

/-! A small multiplier that places several starting points in a common short interval. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p k m : ℕ} [NeZero p] {B : Finset (ZMod p)}

/-- The colour is the index of one of k equal parts of [0,p). -/
def cell (hk : 2 ≤ k) (z : ZMod p) : Fin k :=
  ⟨k*z.val/p,(Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
    (by exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by omega))⟩

private theorem cell_gap (hk : 2 ≤ k) {u v : ZMod p} (h : cell hk u = cell hk v) :
    u.val ≤ v.val + (p-1)/k := by
  have he : k*u.val/p = k*v.val/p := congrArg Fin.val h
  have hu := Nat.lt_mul_div_succ (k*u.val) (NeZero.pos p)
  have hv := Nat.mul_div_le (k*v.val) p
  rw [he,Nat.mul_add,Nat.mul_one] at hu
  have h₁ : k*(u.val-v.val) ≤ p-1 := by rw [Nat.mul_sub]; omega
  have h₂ := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
    (show (u.val-v.val)*k ≤ p-1 by rwa [Nat.mul_comm])
  omega

theorem cell_span (hk : 2 ≤ k) (p : ℕ) [NeZero p] :
    2*((p-1)/k) < p := by
  have h := Nat.mul_div_le (p-1) k
  have := Nat.mul_le_mul_right ((p-1)/k) hk
  have := NeZero.pos p
  omega

theorem cell_bound (hk : 2 ≤ k) {u v : ZMod p} (h : cell hk u = cell hk v) :
    (u-v+((p-1)/k : ℕ) : ZMod p).val ≤ 2*((p-1)/k) := by
  let t := (p-1)/k
  have h₀ : 2*t < p := cell_span hk p
  have h₁ : v.val ≤ u.val+t := cell_gap hk h.symm
  have h₂ : u.val ≤ v.val+t := cell_gap hk h
  have heq : u-v+t = ((u.val+t-v.val : ℕ) : ZMod p) := by
    rw [Nat.cast_sub h₁,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    abel
  change (u-v+t).val ≤ 2*t
  rw [heq,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem repeat_label {α : Type*} [Fintype α] (f : ℕ → α)
    (hc : Fintype.card α ≤ m) :
    ∃ i j : ℕ, j < i ∧ i ≤ m ∧ f i = f j := by
  let F (a : Fin (m+1)) := f a.val
  have hno : ¬Function.Injective F := by
    intro hi
    have := Fintype.card_le_of_injective F hi
    rw [Fintype.card_fin] at this
    omega
  unfold Function.Injective at hno
  push Not at hno
  obtain ⟨u,v,he,hne⟩ := hno
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨v,u,h,Nat.le_of_lt_succ v.isLt,he.symm⟩
  · exact ⟨u,v,h,Nat.le_of_lt_succ u.isLt,he⟩

theorem small_multiplier (hk : 2 ≤ k) (hb : B.Nonempty)
    (hm : k^(B.card-1) ≤ m) (w : ZMod p) :
    ∃ (t : ℕ) (a : ZMod p), 1 ≤ t ∧ t ≤ m ∧
      ∀ b ∈ B, ((b-a)*w*t+((p-1)/k : ℕ) : ZMod p).val ≤ 2*((p-1)/k) := by
  obtain ⟨a,ha⟩ := hb
  let f (n : ℕ) (b : ↥(B.erase a)) := cell hk ((b.val-a)*w*(n : ZMod p))
  have hc : Fintype.card (↥(B.erase a) → Fin k) ≤ m := by
    rwa [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,card_erase_of_mem ha]
  obtain ⟨i,j,hij,hi,hf⟩ := repeat_label f hc
  refine ⟨i-j,a,by omega,by omega,?_⟩
  intro b h
  rw [Nat.cast_sub hij.le,mul_sub]
  apply cell_bound hk
  by_cases he : b=a
  · simp [he]
  · exact congrFun hf ⟨b,mem_erase.mpr ⟨he,h⟩⟩

omit [NeZero p] in
theorem short_progression (hp : p.Prime) (hk : 2 ≤ k) (hb : B.Nonempty)
    (hm : k^(B.card-1) ≤ m) (hmp : m < p) {d : ZMod p} (hd : d ≠ 0) :
    ∃ (u e : ZMod p) (t : ℕ), e ≠ 0 ∧ 1 ≤ t ∧ t ≤ m ∧ (t : ZMod p)*e = d ∧
      ∀ b ∈ B, ∃ i ≤ 2*((p-1)/k), term u e i = b := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,a,ht,htm,hs⟩ := small_multiplier hk hb hm d⁻¹
  have ht₀ : (t : ZMod p) ≠ 0 := by
    intro he
    have := congrArg ZMod.val he
    rw [ZMod.val_zero,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at this
    omega
  let e := (t : ZMod p)⁻¹*d
  have he : e ≠ 0 := mul_ne_zero (inv_ne_zero ht₀) hd
  have heq : (t : ZMod p)*e = d := by unfold e; rw [← mul_assoc,mul_inv_cancel₀ ht₀,one_mul]
  let L : ZMod p := ((p-1)/k : ℕ)
  refine ⟨a-L*e,e,t,he,ht,htm,heq,?_⟩
  intro b h
  refine ⟨((b-a)*d⁻¹*t+L).val,hs b h,?_⟩
  rw [term,ZMod.natCast_zmod_val,add_mul,mul_assoc _ (t : ZMod p) e,heq,
    inv_mul_cancel_right₀ hd]
  abel

end Ouyang
