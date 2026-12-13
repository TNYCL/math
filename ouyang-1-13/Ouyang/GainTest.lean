module

public import Ouyang.Byte

/-!
Bir B kümesinde en küçük sıfır dışı kayıp en az l ise, mümkün yardımcı
küme boylarını sınayarak toplam kümesindeki ek artışı belirliyoruz.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p n k l t r : ℕ} {A B Q T : Finset (ZMod p)}

def atomTest (p n l t : ℕ) : Bool :=
  (3+t < l || 2*n+(3+t)*(3+t+1) < 2*p) &&
    (List.range' 4 t).all fun m =>
      m+t < l || 2*(m-2)*n+(m+t+(m-2))^2 < 2*(m-2)*p

theorem atom_growth (hp : p.Prime) (hb : B.Nonempty)
    (hd : ∀ d : ZMod p, d ≠ 0 → l ≤ loss B B d)
    (hl : t+3 ≤ l) (h : atomTest p B.card l t) : PairGrowth B (t+1) := by
  intro Q hQ
  by_contra! hsmall
  obtain ⟨V,hv,hmin⟩ := small_partner
    (show Partner B Q t from ⟨hQ,by omega,by omega⟩)
  have hsize := partner_size hp hb hv hmin
  have hlow : l ≤ V.card+t := by
    obtain ⟨u,hu,v,hv',hne⟩ := one_lt_card.mp hv.1
    have hsub : ({u,v} : Finset (ZMod p)) ⊆ V := by simp [insert_subset_iff,hu,hv']
    have hle := (card_le_card (Finset.add_subset_add_left (s := B) hsub)).trans hv.2.1
    rw [card_pair_growth] at hle
    have := hd _ (sub_ne_zero.mpr hne)
    omega
  simp only [atomTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  by_cases h₃ : V.card=3
  · have ht := partner_capacity hp hb hv hmin (by omega)
    rw [h₃] at ht
    omega
  have hm : V.card ∈ List.range' 4 t := by
    rw [List.mem_range']
    exact ⟨V.card-4,by omega,by omega⟩
  have hcap := scaled_partner hp hb hv hmin (show 1 ≤ V.card-2 by omega) (by omega)
  exact (h.2 _ hm).elim (by omega) (not_lt_of_ge hcap)

def allowedGain (p n l k : ℕ) : Bool :=
  k+1 ≤ l && (k ≤ 4 || 2*k ≤ l || atomTest p n l (k-2))

def advanceGain (p n l k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => if allowedGain p n l (k+1) then advanceGain p n l (k+1) i else k

def gainFor (p n l : ℕ) := advanceGain p n l 2 l
def depthFor (k : ℕ) := if k=2 then 3 else 1

theorem advance_valid (h : k=2 ∨ 3 ≤ k ∧ allowedGain p n l k) :
    advanceGain p n l k r = 2 ∨
    3 ≤ advanceGain p n l k r ∧ allowedGain p n l (advanceGain p n l k r) := by
  induction r generalizing k with
  | zero => exact h
  | succ i ih =>
    rw [advanceGain]
    split
    · rename_i ha
      exact ih (Or.inr ⟨by omega,ha⟩)
    exact h

theorem chosen_valid (p n l : ℕ) :
    gainFor p n l=2 ∨ 3 ≤ gainFor p n l ∧ allowedGain p n l (gainFor p n l) :=
  advance_valid (Or.inl rfl)

theorem chosen_le (p n : ℕ) (hl : 2 ≤ l) : gainFor p n l ≤ l := by
  have h := chosen_valid p n l
  simp only [allowedGain,Bool.and_eq_true,decide_eq_true_eq] at h
  omega

theorem depth_range (k : ℕ) : 1 ≤ depthFor k ∧ depthFor k ≤ 3 := by
  unfold depthFor;split <;> omega

theorem allowed_growth (hp : p.Prime) (hb : B.Nonempty) (hroom : B.card+16 ≤ p)
    (hd : ∀ d : ZMod p, d ≠ 0 → l ≤ loss B B d)
    (hk : 3 ≤ k) (h : allowedGain p B.card l k) :
    Expansion B 1 k := by
  simp only [allowedGain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨hl,(hk'|hg)|ha⟩ := h
  · rcases (show k=3 ∨ k=4 by omega) with rfl|rfl
    · exact (exact_three hp hb (by omega) (fun d hu => by have := hd d hu;omega)).expand
    exact (exact_four hp hb hroom (fun d hu => by have := hd d hu;omega)).expand
  · intro Q hq
    have hgr := growth_of_no_direction (t := k-2) (Q := Q) hp hb
      (by omega) (fun d hu => by have := hd d hu;omega)
    omega
  have hv := atom_growth hp hb hd (by omega) ha
  have he := hv.expand
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ k)] at he

theorem chosen_growth (hp : p.Prime) (ho : Obstruction A B T)
    (hn : 9 ≤ B.card) (hd : ∀ d : ZMod p, d ≠ 0 → l ≤ loss B B d) :
    Expansion B (depthFor (gainFor p B.card l)) (gainFor p B.card l) := by
  rcases chosen_valid p B.card l with he|⟨hk,ha⟩
  · rw [he]
    intro Q hq
    have := strong_growth hp ho (by omega) hq
    simp only [depthFor,ite_true]
    omega
  rw [depthFor,ite_eq_right (by omega)]
  have ⟨_,hb,hx,hr,_⟩ := ho
  exact allowed_growth hp hb (by omega) hd hk ha

end Ouyang
