module

public import Ouyang.ScaleChoice

/-! Deduce a long occupied or empty interval from two loss bounds. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p t L : ℕ} {A B T Q : Finset (ZMod p)} {u d : ZMod p}

theorem block_of_loss (ht : 1 ≤ t)
    (hs : loss B B d*(t-1) + loss B B (t*d)*(L-t) < B.card) :
    ∃ a : ZMod p, ∀ i < L, term a d i ∈ B := by
  by_contra! hno
  let P (v : ZMod p) := B.filter fun b => b+v ∉ B
  let C (v : ZMod p) (n : ℕ) := P v - (range n).image fun i : ℕ => (i : ZMod p)*d
  have count (v : ZMod p) (n : ℕ) : (C v n).card ≤ loss B B v*n := by
    have hi : ((range n).image fun i : ℕ => (i : ZMod p)*d).card ≤ n :=
      card_image_le.trans_eq (card_range n)
    rw [loss_filter]
    exact card_sub_le.trans (Nat.mul_le_mul_left _ hi)
  have cover : B ⊆ C d (t-1) ∪ C (t*d) (L-t) := by
    intro b hb
    let i := Nat.find (hno b)
    have hbad : i < L ∧ term b d i ∉ B := Nat.find_spec (hno b)
    have hi : 0 < i := by
      by_contra! he
      exact hbad.2 (by simpa [Nat.eq_zero_of_le_zero he,term_start] using hb)
    have hprev (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ i) (n : ℕ) (hn : i-j < n) :
        b ∈ C (j*d) n := by
      have hm : term b d (i-j) ∈ B := by
        by_contra h
        have hlow : i ≤ i-j := Nat.find_min' (hno b) ⟨by omega,h⟩
        omega
      have hnot : term b d (i-j)+j*d ∉ B := by
        rw [← term_add,Nat.sub_add_cancel hj'];exact hbad.2
      exact mem_sub.mpr ⟨_,mem_filter.mpr ⟨hm,hnot⟩,_,mem_image.mpr
        ⟨i-j,mem_range.mpr hn,rfl⟩,add_sub_cancel_right b _⟩
    by_cases hc : t ≤ i
    · exact mem_union_right _ (hprev t ht hc _ (by omega))
    · exact mem_union_left _ (by simpa using hprev 1 (by decide) hi (t-1) (by omega))
  have h := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (count _ _) (count _ _)))
  omega

theorem complement_loss [NeZero p] (B : Finset (ZMod p)) (d : ZMod p) :
    loss Bᶜ Bᶜ d = loss B B d := by
  have he : shifted Bᶜ d \ Bᶜ = B \ shifted B d := by
    ext a
    have hm (U : Finset (ZMod p)) : a ∈ shifted U d ↔ a-d ∈ U := by
      constructor
      · intro h
        obtain ⟨u,hu,rfl⟩ := mem_image.mp h
        simpa using hu
      · exact fun h => mem_image.mpr ⟨_,h,sub_add_cancel _ _⟩
    simp only [mem_sdiff,hm,mem_compl,not_not,and_comm]
  rw [loss,he,loss_reverse]

theorem gap_of_loss (hp : p.Prime) (ht : 1 ≤ t)
    (hs : B.card + (loss B B d*(t-1) + loss B B (t*d)*(L-t)) < p) :
    ∃ a : ZMod p, ∀ i < L, term a (-d) i ∉ B := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have h : loss Bᶜ Bᶜ (-d)*(t-1) + loss Bᶜ Bᶜ (t*(-d))*(L-t) < Bᶜ.card := by
    rw [complement_loss,complement_loss,loss_self_neg,mul_neg,loss_self_neg,card_compl,ZMod.card]
    omega
  obtain ⟨a,ha⟩ := block_of_loss ht h
  exact ⟨a,fun i hi => mem_compl.mp (ha i hi)⟩

theorem order_of_gap (hp : p.Prime) (h : Enclosed Q u d L) (hL : L < p)
    (hgap : ∃ a : ZMod p, ∀ i < L, term a (-d) i ∉ B) : Rectifiable B Q := by
  obtain ⟨a,ha⟩ := hgap
  apply rectifiable_of_cut hp h.1 hL h.2.2.2
  refine ⟨a+u,?_⟩
  intro b hb i hi he
  have h₀ : term a (-d) i = b := by
    unfold term at he ⊢
    calc
      _ = a+u-(u+i*d) := by rw [mul_neg];abel
      _ = b := by rw [← he,add_sub_cancel_right]
  exact ha i hi (h₀.symm ▸ hb)

theorem four_atom_block (hp : p.Prime) (ho : Obstruction A B T) (hn : 65 ≤ B.card)
    (h : FourPartner B Q) (hmin : ∀ U, FourPartner B U → Q.card ≤ U.card) :
    Q.card = 4 ∧ ∃ u d : ZMod p, ∃ L : ℕ, Enclosed Q u d L ∧ L < p ∧
      (∃ a, ∀ i < L, term a d i ∈ B) ∧ (∃ a, ∀ i < L, term a (-d) i ∉ B) := by
  have hcap : 3*B.card ≤ p := by have := ho.2.2.1;have := ho.2.2.2.1;omega
  have hsize := four_size hp ho (by omega) h hmin
  obtain ⟨u,d,L,t,hen,ht,ht',hL,hl,hl'⟩ := four_enclosed hp hcap (by omega) h hsize
  have hu := (Nat.mul_le_mul ht' (show Q.card+1 ≤ 7 by omega))
  have ha := Nat.mul_le_mul hl (show t-1 ≤ 2 by omega)
  have hb := Nat.mul_le_mul hl' (show L-t ≤ 21 by omega)
  have hg := gap_of_loss (B := B) (d := d) (L := L) hp ht (by omega)
  have he : Q.card = 4 := by
    have hq := h.1
    by_contra! hne
    have hr := order_of_gap hp hen (by omega) hg
    obtain ⟨v,hv,hlt⟩ := sum_shrinks hr ho.2.1 ⟨u,hen.2.1⟩
    have hcard := card_erase_of_mem hv
    have hq' := h.2.1
    have hcap' := h.2.2
    have := hmin (Q.erase v) ⟨by omega,by omega,by omega⟩
    omega
  have hm := Nat.mul_le_mul_left t (show Q.card+1 ≤ 5 by omega)
  have hb' := Nat.mul_le_mul hl' (show L-t ≤ 12 by omega)
  exact ⟨he,u,d,L,hen,by omega,block_of_loss ht (by omega),hg⟩

end Ouyang
