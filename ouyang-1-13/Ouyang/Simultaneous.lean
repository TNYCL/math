module

public import Ouyang.Hole

/-! Eşzamanlı yaklaştırmayla her iki ekseni birden doğrusal sıraya alma. -/
@[expose] public section

namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B : Finset (ZMod p)}

variable [NeZero p]

/-- Bir kalıntının [0,p) aralığındaki dört eşit bölmeden hangisinde olduğu. -/
def quarter (z : ZMod p) : Fin 4 :=
  ⟨4*z.val / p, (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
    (by have := ZMod.val_lt z; omega)⟩

private theorem same_quarter {u v : ZMod p} (he : quarter u = quarter v) :
    u.val ≤ v.val + (p-1)/4 := by
  have e : 4*u.val/p = 4*v.val/p := congrArg Fin.val he
  have hu := Nat.lt_mul_div_succ (4*u.val) (NeZero.pos p)
  have hv := Nat.mul_div_le (4*v.val) p
  rw [e, Nat.mul_add,Nat.mul_one] at hu
  omega

theorem quarter_bound {u v : ZMod p} (he : quarter u = quarter v) :
    (u-v+((p-1)/4 : ℕ) : ZMod p).val ≤ 2*((p-1)/4) := by
  let t := (p-1)/4
  have hp := NeZero.pos p
  have h₁ : v.val ≤ u.val+t := same_quarter he.symm
  have h₂ : u.val ≤ v.val+t := same_quarter he
  have heq : u-v+t = ((u.val+t-v.val : ℕ) : ZMod p) := by
    rw [Nat.cast_sub h₁,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    abel
  change (u-v+t).val ≤ 2*t
  rw [heq,ZMod.val_natCast,Nat.mod_eq_of_lt (by unfold t at *; omega)]
  omega

/-- Sabit bir terimi ayırınca geriye |A|−1 tane renklendirilecek fark kalır. -/
private def colors (A : Finset (ZMod p)) (a d : ZMod p) (i : ↥(A.erase a)) : Fin 4 :=
  quarter ((i.val-a)*d)

private theorem coordinate_bound (A : Finset (ZMod p)) (a u v : ZMod p)
    (he : colors A a u = colors A a v) :
    ∀ z ∈ A, ((z-a)*(u-v)+((p-1)/4 : ℕ) : ZMod p).val ≤ 2*((p-1)/4) := by
  intro z hz
  rw [mul_sub]
  apply quarter_bound
  by_cases h : z = a
  · simp [h]
  · exact congrFun he ⟨z,mem_erase.mpr ⟨h,hz⟩⟩

omit [NeZero p] in
theorem simultaneous_cut (hp : p.Prime) (ha : A.Nonempty) (hb : B.Nonempty)
    (hsize : 4^((A.card-1)+(B.card-1)) < p) : Rectifiable A B := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let F (d : ZMod p) := (colors A a d, colors B b d)
  have hcard :
      Fintype.card ((↥(A.erase a) → Fin 4) × (↥(B.erase b) → Fin 4)) < Fintype.card (ZMod p) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_coe,Fintype.card_fin,card_erase_of_mem ha,card_erase_of_mem hb,
      ZMod.card,← pow_add]
    exact hsize
  have hno : ¬ Function.Injective F := fun hi =>
    (not_le.mpr hcard) (Fintype.card_le_of_injective F hi)
  unfold Function.Injective at hno
  push Not at hno
  obtain ⟨u,v,hcol,hne⟩ := hno
  have ha' := coordinate_bound A a u v (congrArg Prod.fst hcol)
  have hb' := coordinate_bound B b u v (congrArg Prod.snd hcol)
  let t : ZMod p := ((p-1)/4 : ℕ)
  let W (x z : ZMod p) := (z-x)*(u-v)+t
  have hinj (x) : Function.Injective (fun z => (W x z).val) := by
    intro z w he
    have he' : W x z = W x w := ZMod.val_injective p he
    unfold W at he'
    exact sub_left_inj.mp (mul_right_cancel₀ (sub_ne_zero.mpr hne) (add_right_cancel he'))
  refine ⟨fun z => ((z-(a+b))*(u-v)+t+t).val,fun z => (W a z).val,fun z => (W b z).val,
    hinj a,hinj b,?_⟩
  intro x hx y hy
  have h₁ : (W a x).val ≤ 2*((p-1)/4) := ha' x hx
  have h₂ : (W b y).val ≤ 2*((p-1)/4) := hb' y hy
  have hsum : x+y-(a+b) = (x-a)+(y-b) := by abel
  have hprod : (x+y-(a+b))*(u-v)+t+t = W a x + W b y := by
    unfold W
    rw [hsum,add_mul]
    abel
  dsimp only
  rw [hprod,ZMod.val_add_of_lt (by have := hp.pos; omega)]

end Ouyang
