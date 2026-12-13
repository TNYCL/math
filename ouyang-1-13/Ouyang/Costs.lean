module

public import Ouyang.Packed

/-!
Doğrulayıcının bir satırı üç ayrı dağılımdan alınan değerleri toplar.
Toplam tutarın sağ tarafı aşmadığı bilgisi, doğrusal birleşimler altında korunur.
-/
@[expose] public section
namespace Ouyang
open Finset
variable {p s b c q k : ℕ} [NeZero p] {X B Y : Finset (ZMod p)}

structure Params where
  p : ℕ
  n : ℕ
  x : ℕ
  y : ℕ
  q : ℕ
  k : ℕ

structure Window where
  sl : ℕ
  sh : ℕ
  bl : ℕ
  bh : ℕ
  cl : ℕ
  ch : ℕ

def Window.contains (z : Window) (s b c : ℕ) :=
  z.sl ≤ s ∧ s ≤ z.sh ∧ z.bl ≤ b ∧ b ≤ z.bh ∧ z.cl ≤ c ∧ c ≤ z.ch

def paramsOf (X B Y : Finset (ZMod p)) (q k : ℕ) : Params :=
  ⟨p,B.card,X.card,Y.card,q,k⟩

structure Cost where
  cross : Packed
  left : Packed
  right : Packed
  limit : ℤ

namespace Cost

def add (v w : Cost) : Cost :=
  ⟨v.cross.add w.cross,v.left.add w.left,v.right.add w.right,v.limit+w.limit⟩

def scale (v : Cost) (r : ℕ) : Cost :=
  ⟨v.cross.scale r,v.left.scale r,v.right.scale r,r*v.limit⟩

def empty : Cost := ⟨.empty,.empty,.empty,0⟩

def Valid (X Y : Finset (ZMod p)) (v : Cost) : Prop :=
  (∑ u, v.cross.get (hits X Y u)) + (∑ u ∈ off p, v.left.get (loss X X u)) +
    (∑ u ∈ off p, v.right.get (loss Y Y u)) ≤ v.limit

theorem valid_empty (X Y : Finset (ZMod p)) : Valid X Y empty := by simp [Valid,empty]

theorem Valid.add {v w : Cost} (hv : Valid X Y v) (hw : Valid X Y w) : Valid X Y (v.add w) := by
  simp only [Valid,Cost.add,Packed.add_get,sum_add_distrib] at *
  omega

theorem Valid.scale {v : Cost} (hv : Valid X Y v) (r : ℕ) : Valid X Y (v.scale r) := by
  simp only [Valid,Cost.scale,Packed.scale_get,← mul_sum,← mul_add] at *
  exact mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg _)

def meanCost (m : Params) (g a e : ℤ) : Cost :=
  ⟨(Packed.monomial 1).scale g,(Packed.monomial 1).scale a,(Packed.monomial 1).scale e,
    g*(m.x*m.y)+a*(m.x*(m.p-m.x : ℤ))+e*(m.y*(m.p-m.y : ℤ))⟩

theorem self_total (X : Finset (ZMod p)) :
    ∑ u ∈ off p, (loss X X u : ℤ) = X.card*((p : ℤ)-X.card) := by
  have h : X.card ≤ p := by simpa [ZMod.card] using card_le_univ X
  rw [← Nat.cast_sub h,← Nat.cast_mul,← loss_total,Nat.cast_sum]

theorem valid_mean (X B Y : Finset (ZMod p)) (q k : ℕ) (g a e : ℤ) :
    Valid X Y (meanCost (paramsOf X B Y q k) g a e) := by
  simp only [Valid,meanCost,paramsOf,Packed.scale_get,Packed.monomial_get,pow_one,
    ← mul_sum,hits_sum_int,self_total,le_refl]

def crossSq (m : Params) := Packed.affineSq (-(m.x : ℤ)*m.y) m.p
def crossCube (m : Params) := Packed.affineCube (-(m.x : ℤ)*m.y) m.p
def selfSq (p a : ℕ) := Packed.affineSq (apex p a) (-(p : ℤ))
def selfCube (p a : ℕ) := Packed.affineCube (apex p a) (-(p : ℤ))

theorem cross_sq (X B Y : Finset (ZMod p)) (q k : ℕ) :
    ∑ u, (crossSq (paramsOf X B Y q k)).get (hits X Y u) = variance X Y := by
  unfold variance
  exact sum_congr rfl fun u _ => by
    simp only [crossSq,paramsOf,Packed.affineSq_get,deviation];ring

theorem cross_cube (X B Y : Finset (ZMod p)) (q k : ℕ) :
    ∑ u, (crossCube (paramsOf X B Y q k)).get (hits X Y u) = third X Y := by
  unfold third
  exact sum_congr rfl fun u _ => by
    simp only [crossCube,paramsOf,Packed.affineCube_get,deviation];ring

omit [NeZero p] in
theorem deviation_self (X : Finset (ZMod p)) (u : ZMod p) :
    deviation X X u = apex p X.card + -(p : ℤ)*loss X X u := by
  have h : (hits X X u : ℤ)+loss X X u=X.card := by exact_mod_cast hits_loss X X u
  unfold deviation apex
  nlinarith only [congrArg (fun a => (p : ℤ)*a) h]

theorem self_sq (X : Finset (ZMod p)) :
    ∑ u ∈ off p, (selfSq p X.card).get (loss X X u) = variance X X-(apex p X.card)^2 := by
  unfold variance
  rw [← add_sum_erase _ _ (mem_univ 0),deviation_self X 0,loss_zero]
  simp only [Nat.cast_zero,mul_zero,add_zero,add_sub_cancel_left]
  exact sum_congr rfl fun u _ => by rw [selfSq,Packed.affineSq_get,deviation_self]

theorem self_cube (X : Finset (ZMod p)) :
    ∑ u ∈ off p, (selfCube p X.card).get (loss X X u) = third X X-(apex p X.card)^3 := by
  unfold third
  rw [← add_sum_erase _ _ (mem_univ 0),deviation_self X 0,loss_zero]
  simp only [Nat.cast_zero,mul_zero,add_zero,add_sub_cancel_left]
  exact sum_congr rfl fun u _ => by rw [selfCube,Packed.affineCube_get,deviation_self]

def varianceCost (m : Params) (i j : ℤ) : Cost :=
  ⟨(crossSq m).scale (2*i*j),(selfSq m.p m.x).scale (-(i^2)),(selfSq m.p m.y).scale (-(j^2)),
    i^2*(apex m.p m.x)^2+j^2*(apex m.p m.y)^2⟩

theorem valid_variance (X B Y : Finset (ZMod p)) (q k : ℕ) (i j : ℤ) :
    Valid X Y (varianceCost (paramsOf X B Y q k) i j) := by
  simp only [Valid,varianceCost,Packed.scale_get,← mul_sum,cross_sq]
  simp only [paramsOf,self_sq]
  nlinarith only [weighted_variance X Y i j]

def thirdCost (m : Params) (i j : ℤ) : Cost :=
  let a := i*((m.p : ℤ)-2*m.x)
  let e := j*((m.p : ℤ)-2*m.y)
  let x := apex m.p m.x
  let y := apex m.p m.y
  ⟨((crossSq m).scale (6*a*e)).add ((crossCube m).scale (-(2*m.p*i*j))),
    ((selfSq m.p m.x).scale (3*a^2)).add ((selfCube m.p m.x).scale (-((m.p : ℤ)*i^2))),
    ((selfSq m.p m.y).scale (3*e^2)).add ((selfCube m.p m.y).scale (-((m.p : ℤ)*j^2))),
    (m.p : ℤ)*(i^2*x^3+j^2*y^3)-3*(a^2*x^2+e^2*y^2)+2*(a*x+e*y)^2⟩

set_option maxHeartbeats 700000 in
theorem valid_third (X B Y : Finset (ZMod p)) (q k : ℕ) (i j : ℤ) :
    Valid X Y (thirdCost (paramsOf X B Y q k) i j) := by
  simp only [Valid,thirdCost,Packed.add_get,Packed.scale_get,sum_add_distrib,← mul_sum,
    cross_sq,cross_cube]
  simp only [paramsOf,self_sq,self_cube]
  have h := axis_moment X Y i j
  dsimp only at h
  nlinarith only [h]

end Cost
end Ouyang
