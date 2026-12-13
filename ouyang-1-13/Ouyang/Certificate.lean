module

public import Ouyang.Rules

/-!
Her aralıktaki en küçük tutarı basamaklarla kontrol ediyoruz.
İki kayıp birlikte değerlendirildiğinde kesişim enerjisi eşitliği de kullanılabilir.
-/
@[expose] public section
namespace Ouyang
open Finset Digits
variable {p s b c q k : ℕ} [NeZero p] {X B Y : Finset (ZMod p)} {z : Window}

def sideRange (p a : ℕ) := min a (p-a)

def adjust (right : Packed) (x y i : ℕ) (extra : ℕ) :=
  let h := (extra : ℤ)*((x : ℤ)-i)
  (right.add (.const (-(h*y)))).add ((Packed.monomial 1).scale h)

theorem adjust_get (right : Packed) (x y i j extra : ℕ) :
    (adjust right x y i extra).get j =
    right.get j - (extra : ℤ)*((x : ℤ)-i)*((y : ℤ)-j) := by
  simp only [adjust,Packed.add_get,Packed.const_get,Packed.scale_get,Packed.monomial_get]
  ring

def lowerPair (m : Params) (sl : ℕ) (v : Cost) (extra : ℕ) (a e : ℤ) : Bool :=
  let x := sideRange m.p m.x
  let y := sideRange m.p m.y
  if extra = 0 then v.left.check sl x a && v.right.check sl y e
  else decide (x < span ∧ v.left.size < half) &&
    (List.range' sl (x+1-sl)).all (fun i =>
      (adjust v.right m.x m.y i extra).check sl y (a+e-v.left.read i))

theorem lower_pair_valid (m : Params) (v : Cost) {sl i j extra : ℕ} {a e : ℤ}
    (h : lowerPair m sl v extra a e)
    (hi : sl ≤ i) (hi' : i ≤ sideRange m.p m.x)
    (hj : sl ≤ j) (hj' : j ≤ sideRange m.p m.y) :
    a+e ≤ v.left.get i + v.right.get j - (extra : ℤ)*((m.x : ℤ)-i)*((m.y : ℤ)-j) := by
  simp only [lowerPair] at h
  split at h
  · rename_i h₀;subst extra
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    simpa using add_le_add (v.left.check_valid h₁ hi hi') (v.right.check_valid h₂ hj hj')
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hh,hv⟩,ha⟩ := h
  have hmem : i ∈ List.range' sl (sideRange m.p m.x+1-sl) := by
    rw [List.mem_range']
    exact ⟨i-sl,by omega,by omega⟩
  have hle := Packed.check_valid _ (ha i hmem) hj hj'
  rw [adjust_get,Packed.read_get _ hv _ (by omega)] at hle
  omega

structure Certificate where
  avgG : ℤ
  avgX : ℤ
  avgY : ℤ
  extra : ℕ
  lowG : ℤ
  lowX : ℤ
  lowY : ℤ
  lines : List Line

def Certificate.total (m : Params) (z : Window) (a : Certificate) :=
  (Cost.meanCost m a.avgG a.avgX a.avgY).add (combine m z a.lines)

def Certificate.check (m : Params) (z : Window) (a : Certificate) : Bool :=
  let v := a.total m z
  a.lines.all (fun l => l.rule.check m z) &&
    (v.cross.add ((Packed.monomial 2).scale a.extra)).check 0 z.ch a.lowG &&
    lowerPair m z.sl v a.extra a.lowX a.lowY &&
    decide (v.limit+(a.extra : ℤ)*m.x*m.y <
      (m.p : ℤ)*a.lowG + ((m.p-1 : ℕ) : ℤ)*(a.lowX+a.lowY))

theorem off_energy (X Y : Finset (ZMod p)) :
    ∑ u, (hits X Y u : ℤ)^2 = (X.card : ℤ)*Y.card +
      ∑ u ∈ off p, ((X.card : ℤ)-loss X X u)*((Y.card : ℤ)-loss Y Y u) := by
  have h : ∑ u, (hits X Y u : ℤ)*hits X Y u =
      ∑ u, (hits X X u : ℤ)*hits Y Y u := by exact_mod_cast hits_energy X Y
  simp_rw [sq]
  rw [h,← add_sum_erase _ _ (mem_univ 0),hits_zero,hits_zero]
  congr 1
  apply sum_congr rfl
  intro u _
  have := hits_loss X X u
  have := hits_loss Y Y u
  congr 1 <;> omega

theorem lower_sum (X Y : Finset (ZMod p)) (v : Cost) (hex : ℕ)
    (h₀ : Cost.Valid X Y v) {g a e : ℤ}
    (hg : ∀ u, g ≤ (v.cross.add ((Packed.monomial 2).scale hex)).get (hits X Y u))
    (hp : ∀ u ∈ off p, a+e ≤ v.left.get (loss X X u)+v.right.get (loss Y Y u) -
      (hex : ℤ)*((X.card : ℤ)-loss X X u)*((Y.card : ℤ)-loss Y Y u)) :
    (p : ℤ)*g + ((p-1 : ℕ) : ℤ)*(a+e) ≤ v.limit+(hex : ℤ)*X.card*Y.card := by
  have h₁ := sum_le_sum (s := univ) (fun u _ => hg u)
  have h₂ := sum_le_sum hp
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Packed.add_get,
    Packed.scale_get,Packed.monomial_get,sum_add_distrib,← mul_sum,off_energy] at h₁
  simp only [sum_const,card_off,nsmul_eq_mul,sum_sub_distrib,sum_add_distrib,mul_assoc,
    ← mul_sum] at h₂
  unfold Cost.Valid at h₀
  nlinarith only [h₀,h₁,h₂]

theorem Certificate.excludes (h : Profile X B Y s b c q k) (hz : z.contains s b c)
    (a : Certificate) (ha : a.check (paramsOf X B Y q k) z) : False := by
  simp only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨hl,hg⟩,hp⟩,hlt⟩ := ha
  let m := paramsOf X B Y q k
  let v := a.total m z
  have hv : Cost.Valid X Y v :=
    (Cost.valid_mean X B Y q k _ _ _).add (combine_valid h hz _ hl)
  have hu : ∀ u, hits X Y u ≤ z.ch := fun u => (h.cap u).trans hz.2.2.2.2.2
  apply hlt.not_ge
  apply lower_sum X Y v a.extra hv
  · exact fun u => Packed.check_valid _ hg (Nat.zero_le _) (hu u)
  intro u hmem
  have hs := h.bound u (mem_off.mp hmem)
  exact lower_pair_valid m v hp (hz.1.trans hs.1) (loss_caps X u) (hz.1.trans hs.2) (loss_caps Y u)

end Ouyang
