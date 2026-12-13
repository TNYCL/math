module

public import Ouyang.CubicTest
public import Ouyang.UnionLimit
public import Ouyang.Registry

/-!
Sabit boyutlar için eksiksiz tarama. Olası b ve c değerleri kapalı
aralıklarda, s değeri ise büyükten küçüğe taranır. Fiyat sınırı bir kez
başarısız olursa daha küçük kayıplar da olanaksızdır.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p s b c q k n i j v l h : ℕ} {us : List Bundle}

def throughout (i j : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range' i (j+1-i)).all f

theorem throughout_apply {f : ℕ → Bool} (ht : throughout i j f) (hi : i ≤ v) (hj : v ≤ j) :
    f v := by
  apply List.all_eq_true.mp ht
  rw [List.mem_range']
  exact ⟨v-i,by omega,by omega⟩

def checkB (us : List Bundle) (m : Params) (s c b : ℕ) : Bool :=
  m.n*m.x < price m.x m.n m.y m.k s b c || covered us m s b c

def checkC (us : List Bundle) (m : Params) (l h s c : ℕ) : Bool :=
  (h ≤ 4 && shiftLimit m l h c < s) ||
    throughout (max (lowB m s) (lowAt m s c)) (min (min c (highB m s)) (m.x+m.y-s-c))
      (checkB us m s c)

def checkS (us : List Bundle) (m : Params) (l h s : ℕ) : Bool :=
  !possibleCube m s ||
    throughout (lowC m s) (min m.x (m.x+m.y-s-lowB m s)) (checkC us m l h s)

def scanLoss (us : List Bundle) (m : Params) (l h : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => if possiblePrice m (i+1) then
      checkS us m l h (i+1) && scanLoss us m l h i
    else true

def scanGroup (us : List Bundle) (m : Params) (l h : ℕ) : Bool :=
  let u := min (m.x/2) (h+6)
  if possiblePrice m u then
    let v := if h ≤ 10 ∧ h < m.n then min u (shiftLimit m l h 0) else u
    scanLoss us m l h v
  else true

variable [NeZero p] {X B Y : Finset (ZMod p)} {d : ZMod p}

omit [NeZero p] in
theorem loss_positive (hp : p.Prime) (hx : X.Nonempty) (hx' : X.card < p) (hd : d ≠ 0) :
    1 ≤ loss X X d := by
  have ht := ZMod.cauchy_davenport hp hx
    (show ({d,0} : Finset (ZMod p)).Nonempty by simp)
  rw [card_pair hd,card_pair_growth,sub_zero] at ht
  omega

theorem Profile.positive (hp : Profile X B Y s b c q k) : 1 ≤ s := by
  have hx := hp.small
  have hy := hp.order
  have hn := hp.many
  have he := hp.total
  obtain ⟨d,hd,hl|hl⟩ := hp.seek
  · exact (loss_positive hp.prime (card_pos.mp (by omega : 0 < X.card)) (by omega) hd).trans hl
  exact (loss_positive hp.prime (card_pos.mp (by omega : 0 < Y.card)) (by omega) hd).trans hl

theorem Profile.clear_s (hp : Profile X B Y s b c q k) (hr : Registry us)
    (hq : 1 ≤ q) (hd : d ≠ 0) (hlo : l ≤ loss B B d) (hhi : loss B B d ≤ h)
    (ht : checkS us (paramsOf X B Y q k) l h s) : False := by
  have hcube := hp.possible_cube
  rw [checkS,hcube,Bool.not_true,Bool.false_or] at ht
  have hs := hp.two_peaks hq
  have hb := hp.low_b (le_refl s)
  have hc := hp.low_c (le_refl s)
  have hh := hp.basic
  have ht' := throughout_apply ht hc (le_min hh.2.2 (by simp only [paramsOf] at hb ⊢;omega))
  rw [checkC] at ht'
  rcases Bool.or_eq_true_iff.mp ht' with hbad|ht'
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hbad
    have := hp.shift_limit hd hlo hhi (by have := hp.many;omega) (le_refl c)
    omega
  have hz := throughout_apply ht' (max_le hb (hp.low_at (le_refl s) (le_refl c)))
    (le_min (le_min hh.2.1 hp.high_b) (by simp only [paramsOf];omega))
  rw [checkB] at hz
  rcases Bool.or_eq_true_iff.mp hz with hbad|hw
  · exact hp.price_bound.not_gt (of_decide_eq_true hbad)
  exact hr.excludes hp hw

theorem Profile.clear_loss (hp : Profile X B Y s b c q k) (hr : Registry us)
    (hq : 1 ≤ q) (hd : d ≠ 0) (hlo : l ≤ loss B B d) (hhi : loss B B d ≤ h)
    (hs : s ≤ i) (ht : scanLoss us (paramsOf X B Y q k) l h i) : False := by
  induction i with
  | zero => have := hp.positive;omega
  | succ i ih =>
    rw [scanLoss,ite_eq_left (hp.possible_price hs)] at ht
    obtain ⟨ht',hl⟩ := Bool.and_eq_true_iff.mp ht
    by_cases hs' : s ≤ i
    · exact ih hs' hl
    rw [← show s=i+1 by omega] at ht'
    exact hp.clear_s hr hq hd hlo hhi ht'

theorem Profile.clear_group (hp : Profile X B Y s b c q k) (hr : Registry us)
    (hq : 1 ≤ q) (hd : d ≠ 0) (hl : loss B B d < B.card)
    (hlo : l ≤ loss B B d) (hhi : loss B B d ≤ h)
    (ht : scanGroup us (paramsOf X B Y q k) l h) : False := by
  have hx := hp.small
  have hy := hp.order
  have hn := hp.many
  have he := hp.total
  have hbound : s ≤ min (X.card/2) (h+6) := by
    obtain ⟨a,ha,hhalf⟩ := half_shift hp.prime (by omega) hx he hp.avoid
    have := hp.bound a ha
    have := hp.bound d hd
    have := shift_control hp.prime hx (hx.trans hy) (by omega) hp.avoid d hl
    omega
  simp only [scanGroup] at ht
  split at ht
  case isFalse => rename_i hno;exact hno (hp.possible_price hbound)
  split at ht
  · rename_i hlen
    exact hp.clear_loss hr hq hd hlo hhi
      (le_min hbound (hp.shift_limit hd hlo hhi hlen.2 (Nat.zero_le c))) ht
  exact hp.clear_loss hr hq hd hlo hhi hbound ht

end Ouyang
