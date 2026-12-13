module

public import Ouyang.Digits

/-! Basamak sınırlarını koruyan doğrusal işlemler. -/
@[expose] public section
namespace Ouyang
open Finset Digits

structure Packed where
  get : ℕ → ℤ
  data : ℤ
  size : ℕ
  correct : encode get = data
  bound : ∀ t < span, (get t).natAbs ≤ size

namespace Packed

def const (a : ℤ) : Packed :=
  ⟨fun _ => a,a*ones span,a.natAbs,encode_const a,fun _ _ => le_rfl⟩

def empty : Packed := ⟨fun _ => 0,0,0,by simp [encode],fun _ _ => le_rfl⟩

def add (v w : Packed) : Packed :=
  ⟨fun t => v.get t+w.get t,v.data+w.data,v.size+w.size,
    by rw [encode_add,v.correct,w.correct],
    fun t h => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (v.bound _ h) (w.bound _ h))⟩

def scale (v : Packed) (a : ℤ) : Packed :=
  ⟨fun t => a*v.get t,a*v.data,a.natAbs*v.size,
    by rw [encode_scale,v.correct],
    fun t h => by rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ (v.bound t h)⟩

def step (i : ℕ) : Packed :=
  ⟨fun t => if t ≤ i then 1 else 0,ones (min (i+1) span),1,by
    rw [← encode_prefix _ (min_le_right _ _)]
    apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    simp only [show (t < min (i+1) span) ↔ t ≤ i by omega],
    fun t _ => by split <;> decide⟩

def monomialCode (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => monomialCode d n + n^d*radix^n

theorem monomial_code (d n : ℕ) :
    (∑ t ∈ range n, (t : ℤ)^d*(radix : ℤ)^t) = monomialCode d n := by
  induction n with
  | zero => simp [monomialCode]
  | succ n ih => rw [sum_range_succ,ih,monomialCode];push_cast;rfl

def monomial (d : ℕ) : Packed :=
  ⟨fun t => (t : ℤ)^d,monomialCode d span,span^d,monomial_code d _,
    fun t ht => by rw [← Nat.cast_pow,Int.natAbs_natCast];exact Nat.pow_le_pow_left ht.le _⟩

def poly (a b c d : ℤ) : Packed :=
  (((const a).add ((monomial 1).scale b)).add ((monomial 2).scale c)).add
    ((monomial 3).scale d)

def affineSq (a b : ℤ) : Packed := poly (a*a) (2*a*b) (b*b) 0
def affineCube (a b : ℤ) : Packed := poly (a^3) (3*a*a*b) (3*a*b*b) (b^3)

@[simp] theorem const_get (a : ℤ) (t : ℕ) : (const a).get t = a := rfl
@[simp] theorem empty_get (t : ℕ) : empty.get t = 0 := rfl
@[simp] theorem add_get (v w : Packed) (t : ℕ) :
    (add v w).get t = v.get t + w.get t := rfl
@[simp] theorem scale_get (v : Packed) (a : ℤ) (t : ℕ) :
    (scale v a).get t = a*v.get t := rfl
@[simp] theorem step_get (i t : ℕ) : (step i).get t = if t ≤ i then 1 else 0 := rfl
@[simp] theorem monomial_get (d t : ℕ) : (monomial d).get t = (t : ℤ)^d := rfl
@[simp] theorem affineSq_get (a b : ℤ) (t : ℕ) :
    (affineSq a b).get t = (a+b*t)^2 := by
  simp only [affineSq,poly,add_get,
      const_get,scale_get,monomial_get]
  ring
@[simp] theorem affineCube_get (a b : ℤ) (t : ℕ) :
    (affineCube a b).get t = (a+b*t)^3 := by
  simp only [affineCube,poly,add_get,
      const_get,scale_get,monomial_get]
  ring

def biased (v : Packed) (lower : ℤ) :=
  (v.data+((half : ℤ)-lower)*ones span).toNat

def read (v : Packed) (t : ℕ) : ℤ := (digit (v.biased 0) t : ℤ)-half

theorem biased_digit (v : Packed) (lower : ℤ) (h : v.size+lower.natAbs < half)
    (t : ℕ) (ht : t < span) :
    (digit (v.biased lower) t : ℤ) = v.get t + ((half : ℤ)-lower) := by
  let f (i : ℕ) := v.get i + ((half : ℤ)-lower)
  have hf (i : ℕ) (hi : i < span) : 0 ≤ f i ∧ f i < radix := by
    have := v.bound i hi
    unfold f;rw [radix_half];omega
  have hv := digit_encode f t ht hf
  rw [show encode f = v.data+((half : ℤ)-lower)*ones span from
    by unfold f;rw [encode_add,v.correct,encode_const]] at hv
  exact hv

theorem read_get (v : Packed) (h : v.size < half) (t : ℕ) (ht : t < span) :
    v.read t = v.get t := by
  have hv := v.biased_digit 0 (by simpa) t ht
  unfold read;omega

/-- Seçilen bütün basamakların yüksek biti, ilgili alt sınırın sağlandığını gösterir. -/
def check (v : Packed) (lo hi : ℕ) (lower : ℤ) : Bool :=
  let m := mask lo hi
  decide (hi < span) && decide (v.size+lower.natAbs < half) &&
    ((v.biased lower &&& m) == m)

theorem check_valid (v : Packed) {lo hi t : ℕ} {lower : ℤ}
    (hc : v.check lo hi lower) (hl : lo ≤ t) (ht : t ≤ hi) :
    lower ≤ v.get t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨hh,hs⟩,he⟩ := hc
  have hm := mask_bit hh hl ht
  have ha := congrArg (fun z : ℕ => z.testBit (width*t+(width-1))) he
  simp only [Nat.testBit_and,hm,Bool.and_true] at ha
  have := (high_digit _ _).mp ha
  have := v.biased_digit lower hs t (by omega)
  omega

end Packed
end Ouyang
