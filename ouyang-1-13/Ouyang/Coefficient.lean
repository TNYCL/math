module

public import Ouyang.Exact
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Prime.Infinite

/-!
Boyut koşulundaki katsayı. Lev'in, Ouyang 1.11(i) içinde aktarılan örneğinin
ℓ = 1 durumunu doğrudan kuruyoruz (arXiv:2503.09121v3, s. 4 ve 10).
Bu örnekler 1.13'teki kapasiteyi tam altı aşar. İki yerine daha küçük sabit
bir katsayı koyarsak yeterince büyük bütün asal sayılarda ihlal oluşur.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p k t : ℕ}

/-- En küçük temsilcisi k veya daha büyük olan kalıntılar. -/
def tailSet (p k : ℕ) : Finset (ZMod p) :=
  (Ico k p).image (fun i : ℕ => (i : ZMod p))

theorem tail_mem (ht : t < p) : (t : ZMod p) ∈ tailSet p k ↔ k ≤ t := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
    by_contra hh
    exact cast_ne hi₂ ht (by omega) he
  · exact fun h => mem_image.mpr ⟨t,mem_Ico.mpr ⟨h,ht⟩,rfl⟩

theorem tail_card (p k : ℕ) : (tailSet p k).card = p-k := by
  unfold tailSet
  rw [card_image_of_injOn, Nat.card_Ico]
  intro i hi j hj he
  by_contra hne
  exact cast_ne (mem_Ico.mp hi).2 (mem_Ico.mp hj).2 hne he

def levColumns (p k : ℕ) : Finset (ZMod p) :=
  {0,(k : ZMod p)} ∪ tailSet p (2*k)

def levRows (p k : ℕ) : Finset (ZMod p) :=
  -segment p (k+2)

def levChoice (p k : ℕ) (b : ZMod p) : ZMod p :=
  ↑(if (-b).val = 0 then 0 else if (-b).val ≤ k then k else 2*k : ℕ)

theorem lev_mem (hk : 1 ≤ k) (hp : 3*k ≤ p) (ht : t < p) :
    (t : ZMod p) ∈ levColumns p k ↔ t = 0 ∨ t = k ∨ 2*k ≤ t := by
  rw [levColumns, mem_union, mem_insert, mem_singleton, tail_mem ht]
  have h0 : (t : ZMod p) = 0 ↔ t = 0 := by
    rw [← Nat.cast_zero (R := ZMod p)]
    exact ⟨fun h => of_not_not (fun hne => cast_ne ht (by omega : 0 < p) hne h), congrArg _⟩
  have h1 : (t : ZMod p) = k ↔ t = k :=
    ⟨fun h => of_not_not (fun hne => cast_ne ht (by omega : k < p) hne h), congrArg _⟩
  rw [h0,h1,or_assoc]

theorem lev_card (hk : 1 ≤ k) (hp : 3*k ≤ p) :
    (levColumns p k).card + 2*k = p+2 := by
  have hn : (0 : ZMod p) ≠ k := by
    simpa only [Nat.cast_zero] using
      cast_ne (by omega : 0 < p) (by omega : k < p) (by omega)
  have hd : Disjoint ({0,(k : ZMod p)} : Finset (ZMod p)) (tailSet p (2*k)) := by
    rw [disjoint_left]
    intro i hi ha
    rcases mem_insert.mp hi with h|h
    · rw [h, ← Nat.cast_zero (R := ZMod p), tail_mem (by omega : 0 < p)] at ha
      omega
    · rw [mem_singleton.mp h, tail_mem (by omega : k < p)] at ha
      omega
  rw [levColumns, card_union_of_disjoint hd, card_pair hn, tail_card]
  omega

theorem lev_rows_card (hk : 1 ≤ k) (hp : 3*k ≤ p) :
    (levRows p k).card = k+2 := by
  rw [levRows,card_neg,segment_card (by omega)]

theorem lev_valid (hk : 1 ≤ k) (hp : 3*k ≤ p) :
    ValidMap (levColumns p k) (levRows p k) (levChoice p k) := by
  intro b _
  unfold levChoice
  split_ifs <;> rw [lev_mem hk hp (by omega)] <;> omega

theorem lev_sums (hk : 1 ≤ k) (hp : 3*k ≤ p) :
    restricted (levColumns p k) (levRows p k) (levChoice p k) = tailSet p k := by
  ext z
  rw [mem_restricted]
  constructor
  · rintro ⟨b,hb,a,ha,hne,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [mem_range] at hj
    let : NeZero p := ⟨by omega⟩
    let t := (a + -(j : ZMod p)).val
    have ht : t < p := ZMod.val_lt _
    have he : (t : ZMod p) = a + -(j : ZMod p) := ZMod.natCast_zmod_val _
    rw [← he,tail_mem ht]
    by_contra hlt
    have hae : a = ((t+j : ℕ) : ZMod p) := by rw [Nat.cast_add,he,neg_add_cancel_right]
    rw [hae,lev_mem hk hp (by omega)] at ha
    apply hne
    rw [hae,levChoice,neg_neg,ZMod.val_natCast_of_lt (by omega : j < p)]
    congr 1
    split_ifs <;> omega
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [mem_Ico] at hi
    let u := max i (2*k)
    let j := u-i
    have hu : 2*k ≤ u := le_max_right _ _
    have hup : u < p := by unfold u; omega
    have hj : j ≤ k := by unfold j u; omega
    have ht : j < p := by omega
    refine ⟨-(j : ZMod p),mem_neg.mpr ⟨_,mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩,rfl⟩,
      (u : ZMod p),(lev_mem hk hp hup).mpr (.inr (.inr hu)),?_,?_⟩
    · rw [levChoice,neg_neg,ZMod.val_natCast_of_lt ht]
      apply cast_ne hup <;> split_ifs <;> omega
    · have hij : i+j=u := by unfold j u; omega
      rw [← hij,Nat.cast_add,add_neg_cancel_right]

/-- Lev ailesinin sayısal özellikleri. Burada m + 2n = p + 6 ve
farklı toplamların sayısı önerilen alt sınırın tam bir altındadır. -/
theorem lev_family (hk : 5 ≤ k) (hp : 3*k ≤ p) :
    ∃ (A B : Finset (ZMod p)) (f : ↥B → ↥A),
      B.card = k+2 ∧ B.Nonempty ∧ B.card ≤ A.card ∧ A.card+B.card < p ∧
      A.card+2*B.card = p+6 ∧
      {z : ZMod p | ∃ (a : ↥A) (b : ↥B), a ≠ f b ∧ a.val+b.val = z}.ncard + 4 =
        A.card+B.card := by
  have hk' : 1 ≤ k := by omega
  have ha := lev_card hk' hp
  have hb := lev_rows_card hk' hp
  have hv := lev_valid hk' hp
  refine ⟨levColumns p k,levRows p k,fun b => ⟨levChoice p k b.val,hv b.val b.property⟩,
    hb,card_pos.mp (by omega),by omega,by omega,by omega,?_⟩
  rw [sumset_formula,Set.ncard_coe_finset,restrict_valid,lev_sums hk' hp,tail_card]
  omega

/-- Her c < 2 için yeterince büyük her asal sayıda, hatta |A|+|B| < p
olduğunda bile, |A|+c|B| < p koşulu eşitsizliği garanti etmez. -/
theorem coefficient_failure (c : ℝ) (hc : c < 2) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
    ∃ (A B : Finset (ZMod p)) (f : ↥B → ↥A),
      B.Nonempty ∧ B.card ≤ A.card ∧ A.card + B.card < p ∧ A.card + 2*B.card = p+6 ∧
      (A.card : ℝ) + c * (B.card : ℝ) < (p : ℝ) ∧
      {z : ZMod p | ∃ (a : ↥A) (b : ↥B), a ≠ f b ∧ a.val+b.val = z}.ncard + 4 =
        A.card+B.card := by
  have hpos : 0 < 2-c := by linarith
  obtain ⟨t,ht⟩ := exists_nat_gt (6 / (2-c))
  refine ⟨3*(t+5),?_⟩
  intro p _ hp
  obtain ⟨A,B,f,hb,hne,hsize,hsmall,he,hf⟩ := lev_family (k := t+5) (by omega) hp
  refine ⟨A,B,f,hne,hsize,hsmall,he,?_,hf⟩
  have h1 : (A.card : ℝ) + 2 * (B.card : ℝ) = (p : ℝ) + 6 := by exact_mod_cast he
  have h2 : (t : ℝ) ≤ B.card := Nat.cast_le.mpr (by omega)
  have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
  have h4 := (div_lt_iff₀ hpos).mp ht
  linarith only [h1,h3,h4]

/-- Tüm asal sayılar ve boş olmayan kümeler için geçerli olan katsayıların
tam kümesi. Varsayım 1.13 bu kümenin en küçük katsayısını kullanır. -/
theorem coefficient_iff (c : ℝ) :
    (∀ (p : ℕ), p.Prime → ∀ (A B : Finset (ZMod p)) (f : ↥B → ↥A),
      B.Nonempty → B.card ≤ A.card → (A.card : ℝ) + c * (B.card : ℝ) ≤ (p : ℝ) →
      (A.card : ℤ) + B.card - 3 ≤
      ({z : ZMod p | ∃ (a : ↥A) (b : ↥B), a ≠ f b ∧ a.val+b.val = z}.ncard : ℤ)) ↔
      2 ≤ c := by
  constructor
  · intro hh
    by_contra! hc
    obtain ⟨N,hN⟩ := coefficient_failure c hc
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes N
    obtain ⟨A,B,f,hb,hsize,_,_,hsmall,he⟩ := hN p hprime hp
    have h := hh p hprime A B f hb hsize hsmall.le
    omega
  · intro hc p hp A B f hb hsize hcap
    apply ouyang_explicit hp A B f hb hsize
    have hr : (A.card : ℝ) + 2 * (B.card : ℝ) ≤ (p : ℝ) :=
      le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))) hcap
    exact_mod_cast hr

/-- 17 asalında n = 7. Bu örnek, m+n < p koşulunun yetmediğini gösterir. -/
theorem lev_seventeen :
    let A := levColumns 17 5
    let B := levRows 17 5
    let f := levChoice 17 5
    A = {0,5,10,11,12,13,14,15,16} ∧ B = {0,11,12,13,14,15,16} ∧
    A.card = 9 ∧ B.card = 7 ∧ A.card + B.card < 17 ∧ A.card + 2*B.card = 23 ∧
    (∀ b ∈ B, f b ∈ A) ∧ restricted A B f = {5,6,7,8,9,10,11,12,13,14,15,16} ∧
    (restricted A B f).card + 3 < A.card+B.card := by
  decide +kernel

end Ouyang
