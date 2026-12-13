module

public import Ouyang.Profile

/-!
Birden çok tamsayı eşitsizliği tek bir doğal sayı hesabıyla denetlemek için
taban açılımı. Basamakların birbirini etkilemediğini aşağıda kanıtlıyoruz.
-/
@[expose] public section
namespace Ouyang.Digits
open Finset

def width : ℕ := 224
def span : ℕ := 128
def radix : ℕ := 2^width
def half : ℕ := 2^(width-1)
def ones (n : ℕ) := (radix^n-1)/(radix-1)

theorem radix_gt : 1 < radix := by decide
theorem half_pos : 0 < half := by decide
theorem radix_half : radix = 2*half := by decide

theorem ones_eq (n : ℕ) : ones n = ∑ t ∈ range n, radix^t := by
  have h : (∑ t ∈ range n, radix^t)*(radix-1)+1 = radix^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,pow_succ]
      have he : radix^n*(radix-1)+radix^n = radix^n*radix := by
        rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel radix_gt.le]
      omega
  unfold ones
  rw [← h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (show 0 < radix-1 by
    have := radix_gt;omega)]

def encode (f : ℕ → ℤ) : ℤ := ∑ t ∈ range span, f t * (radix : ℤ)^t
def digit (z t : ℕ) : ℕ := (z >>> (width*t)) % radix

theorem digit_sum (f : ℕ → ℕ) (n t : ℕ) (ht : t < n) (hf : ∀ i < n, f i < radix) :
    digit (∑ i ∈ range n, f i * radix^i) t = f t := by
  have hr := radix_gt
  have hdiv (z t : ℕ) : digit z t = z / radix^t % radix := by
    rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]
    rfl
  induction n generalizing t f with
  | zero => omega
  | succ n ih =>
    let g (i : ℕ) := f (i+1)
    let z := ∑ i ∈ range n, g i * radix^i
    have h : (∑ i ∈ range (n+1), f i * radix^i) = f 0 + z*radix := by
      rw [sum_range_succ',pow_zero,mul_one,add_comm,show z = _ from rfl,sum_mul]
      apply congrArg (f 0 + ·)
      exact sum_congr rfl fun i _ => by rw [pow_succ,mul_assoc]
    have h₀ := hf 0 (by omega)
    rw [h,hdiv]
    cases t with
    | zero =>
      rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h₀]
    | succ t =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by omega : 0 < radix),
        Nat.div_eq_of_lt h₀,zero_add,← hdiv]
      exact ih g t (by omega) (fun i hi => hf _ (by omega))

theorem digit_encode (f : ℕ → ℤ) (t : ℕ) (ht : t < span)
    (hf : ∀ i < span, 0 ≤ f i ∧ f i < radix) :
    (digit (encode f).toNat t : ℤ) = f t := by
  have h : encode f = ((∑ i ∈ range span, (f i).toNat * radix^i : ℕ) : ℤ) := by
    unfold encode
    rw [Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (hf i (mem_range.mp hi)).1]
  rw [h,Int.toNat_natCast,digit_sum (fun i => (f i).toNat) _ _ ht
    (fun i hi => by have := hf i hi;omega),Int.toNat_of_nonneg (hf t ht).1]

theorem high_digit (z t : ℕ) :
    z.testBit (width*t+(width-1)) = true ↔ half ≤ digit z t := by
  rw [← Nat.testBit_shiftRight]
  let v := z >>> (width*t)
  have hw : width-1 < width := by decide
  have hb : (digit z t).testBit (width-1) = v.testBit (width-1) := by
    unfold digit radix
    rw [Nat.testBit_mod_two_pow,decide_eq_true hw,Bool.true_and]
  rw [← hb,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_iff]
  change digit z t / half % 2 = 1 ↔ half ≤ digit z t
  have hlt : digit z t < 2*half := by
    rw [← radix_half]; exact Nat.mod_lt _ (by have := radix_gt;omega)
  have hl : digit z t / half < 2 := (Nat.div_lt_iff_lt_mul half_pos).mpr hlt
  rw [Nat.mod_eq_of_lt hl]
  constructor
  · intro h
    have := (Nat.le_div_iff_mul_le half_pos).mp h.ge
    omega
  intro h
  have := (Nat.le_div_iff_mul_le half_pos).mpr (show 1*half ≤ digit z t by omega)
  omega

theorem encode_const (a : ℤ) : encode (fun _ => a) = a * ones span := by
  rw [encode,← mul_sum,ones_eq,Nat.cast_sum];simp

theorem encode_add (f g : ℕ → ℤ) :
    encode (fun t => f t + g t) = encode f + encode g := by
  simp only [encode,add_mul,sum_add_distrib]

theorem encode_scale (a : ℤ) (f : ℕ → ℤ) :
    encode (fun t => a*f t) = a * encode f := by
  simp only [encode,mul_assoc,mul_sum]

theorem encode_prefix (n : ℕ) (hn : n ≤ span) :
    encode (fun t => if t < n then 1 else 0) = (ones n : ℤ) := by
  simp only [encode,ite_mul,one_mul,zero_mul,← sum_filter]
  have he : (range span).filter (fun i => i < n) = range n := by
    ext;simp;omega
  rw [he,ones_eq,Nat.cast_sum];simp

def mask (lo hi : ℕ) := half*(ones (hi+1)-ones lo)

theorem mask_bit {lo hi t : ℕ} (hh : hi < span) (hl : lo ≤ t) (ht : t ≤ hi) :
    (mask lo hi).testBit (width*t+(width-1)) = true := by
  let f (i : ℕ) : ℤ := if lo ≤ i ∧ i ≤ hi then half else 0
  have he : encode f = (mask lo hi : ℤ) := by
    have hf : f = (fun i : ℕ => (half : ℤ) *
        ((if i < hi+1 then 1 else 0) + (-1 : ℤ) * (if i < lo then 1 else 0))) := by
      funext i;unfold f;split_ifs <;> omega
    have hm : ones lo ≤ ones (hi+1) := by
      rw [ones_eq,ones_eq]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    rw [hf,encode_scale,encode_add,encode_scale,encode_prefix _ (by omega),
      encode_prefix _ (by omega),mask,Nat.cast_mul,Nat.cast_sub hm]
    ring
  have hf (i) (_ : i < span) : 0 ≤ f i ∧ f i < radix := by
    unfold f;have := half_pos;rw [radix_half];split <;> omega
  have hv := digit_encode f t (by omega) hf
  rw [he,Int.toNat_natCast,show f t = half from ite_eq_left ⟨hl,ht⟩] at hv
  rw [high_digit];omega

end Ouyang.Digits
