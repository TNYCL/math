module

public import Ouyang.Coordinates

/-! İki kaydırmanın kısa bir bağıntısı yoksa yönlü yolların izdüşümleri sınırlıdır. -/
@[expose] public section
namespace Ouyang
open Finset
variable {p r s n : ℕ} {a b z : ZMod p} {x y : ℕ → ℤ} {w : ℕ → ZMod p}
    {P N R S : Finset (ZMod p)}

/-- Kısa tamsayı bağıntılarının yokluğu. -/
def FreeBox (a b : ZMod p) (r s : ℕ) : Prop :=
  ∀ i j : ℤ, -(r : ℤ) ≤ i → i ≤ r → -(s : ℤ) ≤ j → j ≤ s →
    (i : ZMod p)*a + (j : ZMod p)*b = 0 → i = 0 ∧ j = 0

theorem FreeBox.swap (h : FreeBox a b r s) : FreeBox b a s r := by
  intro i j hi hi' hj hj' he
  exact (h j i hj hj' hi hi' (by rw [add_comm];exact he)).symm

theorem FreeBox.reverse (h : FreeBox a b r s) : FreeBox (-a) b r s := by
  intro i j hi hi' hj hj' he
  have := h (-i) j (by omega) (by omega) hj hj' (by simpa using he)
  omega

/-- Bir eksende artış ancak P üzerinden geçerken gerçekleşir. -/
def Lane (w : ℕ → ZMod p) (P : Finset (ZMod p)) (x : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ i < n, x (i+1) ≤ x i+1 ∧ (x i < x (i+1) → w i ∈ P)

def Span (x : ℕ → ℤ) (n r : ℕ) : Prop := ∀ i ≤ n, ∀ j ≤ n, x i-x j ≤ r

private theorem crosses (hl : Lane w P x n) {i : ℕ} {m : ℤ} (hx : x i ≤ m)
    (hi : i ≤ n) (hn : m < x n) : ∃ j < n, x j = m ∧ w j ∈ P := by
  classical
  have hex : ∃ j, i ≤ j ∧ j ≤ n ∧ m < x j := ⟨n,hi,le_rfl,hn⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    have ht := Nat.find_spec hex
    have hn' : i ≠ Nat.find hex := by
      intro he
      rw [he] at hx
      omega
    omega)
  have hm := Nat.find_spec hex
  rw [hk] at hm
  have hmx : m < x (k+1) := hm.2.2
  have hi' : i ≤ k := by
    by_contra! h
    rw [show i=k+1 by omega] at hx
    omega
  have hk' : k < n := by omega
  have hb : x k ≤ m := by
    by_contra! h
    have := Nat.find_min' hex (show i ≤ k ∧ k ≤ n ∧ m < x k from ⟨hi',by omega,h⟩)
    omega
  have hs := hl k hk'
  exact ⟨k,hk',by omega,hs.2 (by omega)⟩

/-- Bir birimlik artışların r+1 farklı yüksekliğe ulaşması r+1 farklı
başlangıç noktası gerektirir. -/
private theorem lane_end (h : FreeBox a b r s) (hp : P.card ≤ r)
    (hw : ∀ i, w i = z + ((x i : ℤ) : ZMod p)*a + ((y i : ℤ) : ZMod p)*b)
    (hl : Lane w P x (n+1)) (hy : Span y n s) (i : ℕ) (hi : i ≤ n+1) :
    x (n+1)-x i ≤ r := by
  by_contra! hbad
  have he (j : ℕ) (hj : j ∈ range (r+1)) :
      ∃ k < n+1, x k = x i+j ∧ w k ∈ P := by
    have := mem_range.mp hj
    exact crosses hl (by omega) hi (by omega)
  choose! k hk heq hmem using he
  have hcard : (range (r+1)).card ≤ P.card := by
    apply card_le_card_of_injOn (fun j => w (k j))
    · exact hmem
    · intro u hu v hv huv
      have h₁ := heq u hu
      have h₂ := heq v hv
      have hu' := mem_range.mp hu
      have hv' := mem_range.mp hv
      have h₃ := hy (k u) (Nat.le_of_lt_succ (hk u hu)) (k v) (Nat.le_of_lt_succ (hk v hv))
      have h₄ := hy (k v) (Nat.le_of_lt_succ (hk v hv)) (k u) (Nat.le_of_lt_succ (hk u hu))
      have he₀ : (((x (k u)-x (k v) : ℤ) : ZMod p))*a +
          (((y (k u)-y (k v) : ℤ) : ZMod p))*b = 0 := by
        have hz : w (k u)-w (k v) = 0 := sub_eq_zero.mpr huv
        rw [← hz]
        rw [hw,hw,Int.cast_sub,Int.cast_sub,sub_mul,sub_mul]
        abel
      have := h _ _ (by omega) (by omega) (by omega) (by omega) he₀
      omega
  rw [card_range] at hcard
  omega

private theorem next_span (h : FreeBox a b r s) (hp : P.card ≤ r) (hn : N.card ≤ r)
    (hw : ∀ i, w i = z + ((x i : ℤ) : ZMod p)*a + ((y i : ℤ) : ZMod p)*b)
    (hl : Lane w P x (n+1)) (hl' : Lane w N (-x) (n+1))
    (hx : Span x n r) (hy : Span y n s) : Span x (n+1) r := by
  intro i hi j hj
  by_cases hi' : i = n+1
  · subst i
    exact lane_end h hp hw hl hy j hj
  by_cases hj' : j = n+1
  · subst j
    have hw' (t) : w t = z + (((-x) t : ℤ) : ZMod p)*(-a) + ((y t : ℤ) : ZMod p)*b := by
      simpa using hw t
    have := lane_end h.reverse hn hw' hl' hy i hi
    simp only [Pi.neg_apply] at this
    omega
  exact hx i (by omega) j (by omega)

theorem box_spans (h : FreeBox a b r s) (hp : P.card ≤ r) (hn : N.card ≤ r)
    (hr : R.card ≤ s) (hs : S.card ≤ s)
    (hw : ∀ i, w i = z + ((x i : ℤ) : ZMod p)*a + ((y i : ℤ) : ZMod p)*b)
    (hl : Lane w P x n) (hl' : Lane w N (-x) n)
    (hv : Lane w R y n) (hv' : Lane w S (-y) n) : Span x n r ∧ Span y n s := by
  induction n with
  | zero => simp [Span]
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih (fun i hi => hl i (by omega)) (fun i hi => hl' i (by omega))
      (fun i hi => hv i (by omega)) (fun i hi => hv' i (by omega))
    have hw' (t) : w t = z + ((y t : ℤ) : ZMod p)*b + ((x t : ℤ) : ZMod p)*a := by
      rw [hw]; abel
    exact ⟨next_span h hp hn hw hl hl' hx hy,next_span h.swap hr hs hw' hv hv' hy hx⟩

end Ouyang
