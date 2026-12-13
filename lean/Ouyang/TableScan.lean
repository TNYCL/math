module

public import Ouyang.WindowScan
public import Ouyang.GainTest

/-!
Numerical definitions for the scan. Partition the minimum loss of B into closed intervals and
prove a common growth bound throughout each interval.
-/
@[expose] public section
namespace Ouyang

def bands : List (ℕ × ℕ) :=
  [(2,3),(4,4),(5,5),(6,6),(7,8),(9,10),(11,14),(15,18),(19,23),(24,29),(30,99)]

def scanBand (us : List Bundle) (p n x : ℕ) (a : ℕ × ℕ) : Bool :=
  n ≤ a.1 ||
    let k := gainFor p n a.1
    scanGroup us ⟨p,n,x,p+4-n-x,depthFor k,k⟩ a.1 a.2

def scanSize (us : List Bundle) (p n x : ℕ) : Bool :=
  (81 ≤ p && x*x < x+(p+1-n-5)*2) || bands.all (scanBand us p n x)

def upperSide (p n : ℕ) :=
  min (min 96 ((n-2)*(n-2))) (min (3*n-8) (min (p-2*n) ((p+4-n)/2)))

def scanRow (us : List Bundle) (p n : ℕ) : Bool :=
  throughout n (upperSide p n) (scanSize us p n)

def scanPrime (us : List Bundle) (p : ℕ) : Bool :=
  throughout 9 (p/3) (scanRow us p)

theorem bands_cover {r : ℕ} (hl : 2 ≤ r) (hr : r ≤ 96) :
    ∃ a ∈ bands, 2 ≤ a.1 ∧ a.1 ≤ r ∧ r ≤ a.2 := by
  have hb : throughout 2 96 (fun v => bands.any (fun a => 2 ≤ a.1 && a.1 ≤ v && v ≤ a.2)) := by
    decide +kernel
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp (throughout_apply hb hl hr)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨a,ha,by omega⟩

end Ouyang
