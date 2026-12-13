module

public import Ouyang.Hole
public import Ouyang.Parity

/-! Sıfırdan farklı bir adım için çevrimsel koordinatlar ve iki parçalı kümeler. -/
@[expose] public section

namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {u d v : ZMod p} {B : Finset (ZMod p)} {i j : ℕ}

theorem term_add (u d : ZMod p) (i j : ℕ) :
    term u d (i + j) = term u d i + j * d := by
  rw [term, term, Nat.cast_add, add_mul, add_assoc]

theorem term_start (u d : ZMod p) : term u d 0 = u := by simp [term]

theorem term_next (u d : ZMod p) (i : ℕ) : term u d (i+1) = term u d i + d := by
  simp [term_add]

theorem term_cycle (u d : ZMod p) (i : ℕ) : term u d (i + p) = term u d i := by
  simp [term_add]

theorem term_shift (u d : ZMod p) (i j : ℕ) :
    term (term u d i) d j = term u d (i + j) := (term_add _ _ _ _).symm

theorem term_index (hp : p.Prime) (hd : d ≠ 0) (u v : ZMod p) :
    ∃ i < p, term u d i = v := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨((v-u)*d⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [term, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hd]
  abel

/-- İndisi p'den küçük bütün terimleri sayılarla işaretleyebiliriz. -/
theorem count_terms [NeZero p] (hp : p.Prime) (hd : d ≠ 0) (u : ZMod p)
    (P : ZMod p → Prop) [DecidablePred P] :
    (univ.filter P).card = ((range p).filter fun i => P (term u d i)).card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  symm
  apply card_bij (fun i _ => term u d i)
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · exact fun i hi j hj => term_inj hp hd (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1)
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := term_index hp hd u z
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, (mem_filter.mp hz).2⟩, rfl⟩

/-- Sınırlı bir doğal sayı aralığında aşağıya kapalı bir özellik bir başlangıç
parçasıdır. İlk terim içeride, son terim dışarıdadır. -/
private theorem initial_segment (P : ℕ → Prop) {m : ℕ} (hpos : 0 < m)
    (hstart : P 0) (hend : ¬ P (m-1)) (hdown : ∀ i, i+1 < m → P (i+1) → P i) :
    ∃ a, 0 < a ∧ a < m ∧ ∀ i < m, P i ↔ i < a := by
  classical
  have hex : ∃ j, ¬ P j := ⟨m-1, hend⟩
  let a := Nat.find hex
  have hna : ¬ P a := Nat.find_spec hex
  have ha : a ≤ m-1 := Nat.find_min' hex hend
  have he : a ≠ 0 := fun h => hna (h.symm ▸ hstart)
  refine ⟨a, by omega, by omega, ?_⟩
  intro i hi
  constructor
  · intro hp'
    by_contra! hge
    induction i, hge using Nat.le_induction with
    | base => exact hna hp'
    | succ i hle ih => exact ih (by omega) (hdown i hi hp')
  · exact fun h => Classical.byContradiction (Nat.find_min hex h)

/-- l ve s dolu parçaların, g ve w aralardaki boşlukların uzunluklarıdır. -/
structure TwoBlocks (B : Finset (ZMod p)) (u d : ZMod p) (l g s w : ℕ) : Prop where
  left : 0 < l
  gap : 0 < g
  right : 0 < s
  tail : 0 < w
  length : l + g + s + w = p
  size : l + s = B.card
  mem : ∀ i < p, term u d i ∈ B ↔ i < l ∨ l + g ≤ i ∧ i < l + g + s

variable {l g s w : ℕ}

theorem TwoBlocks.rotate (h : TwoBlocks B u d l g s w) :
    TwoBlocks B (term u d (l+g)) d s w l g := by
  have ⟨hl,hg,hs,hw,hp,hn,hm⟩ := h
  refine ⟨hs,hw,hl,hg,by omega,by omega,?_⟩
  intro i hi
  rw [term_shift]
  by_cases hle : l + g + i < p
  · rw [hm _ hle]
    omega
  · rw [show l+g+i = (l+g+i-p)+p by omega, term_cycle, hm _ (by omega)]
    omega

/-- İki başlangıç noktası bulunursa d doğrultusunda tam iki parça vardır. -/
theorem blocks_of_two (hp : p.Prime) (hd : d ≠ 0) (he : loss B B d = 2) :
    ∃ u l g s w, TwoBlocks B u d l g s w ∧ g ≤ w := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [← loss_reverse] at he
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp he
  have hstart (z) (h : z = u ∨ z = v) : z ∈ B ∧ z ∉ shifted B d :=
    mem_sdiff.mp (by rw [he]; simpa using h)
  have ⟨hu,hu'⟩ := hstart u (.inl rfl)
  have ⟨hv,hv'⟩ := hstart v (.inr rfl)
  obtain ⟨j,hj,hvpos⟩ := term_index hp hd u v
  have hj' : 0 < j := by
    by_contra! hz
    apply huv
    simpa [Nat.eq_zero_of_le_zero hz, term_start] using hvpos
  have hstep (i) (hi : i + 1 < p) (hne : i + 1 ≠ j)
      (hin : term u d (i+1) ∈ B) : term u d i ∈ B := by
    have hprev : term u d (i+1) ∈ shifted B d := by
      by_contra hnot
      have hs' := mem_sdiff.mpr ⟨hin,hnot⟩
      rw [he, mem_insert, mem_singleton] at hs'
      rcases hs' with h|h
      · have hi' := term_inj hp hd hi hp.pos (h.trans (term_start u d).symm)
        omega
      · exact hne (term_inj hp hd hi hj (h.trans hvpos.symm))
    obtain ⟨z,hz,eq⟩ := mem_image.mp hprev
    rw [term_next] at eq
    exact (add_right_cancel eq) ▸ hz
  have hprev (i) (ho : term u d (i+1) ∉ shifted B d) : term u d i ∉ B := by
    intro hm
    exact ho (mem_image.mpr ⟨_, hm, (term_next _ _ _).symm⟩)
  have hjend : term u d (j-1) ∉ B :=
    hprev _ (by rw [Nat.sub_add_cancel hj', hvpos]; exact hv')
  have hpend : term u d (p-1) ∉ B :=
    hprev _ (by rw [Nat.sub_add_cancel hp.pos, show term u d p = u by simp [term]]
                exact hu')
  obtain ⟨l,hl,hlj,hleft⟩ := initial_segment (fun i => term u d i ∈ B) hj'
    (by simpa [term_start]) hjend (fun i hi => hstep i (by omega) (by omega))
  obtain ⟨s,hs,hsp,hright⟩ := initial_segment (m := p-j) (fun k => term u d (j+k) ∈ B)
    (by omega) (by simpa [hvpos]) (by rwa [show j + (p - j - 1) = p - 1 by omega])
    (fun i hi => by rw [← add_assoc]; exact hstep _ (by omega) (by omega))
  have hm (i) (hi : i < p) : term u d i ∈ B ↔ i < l ∨ j ≤ i ∧ i < j + s := by
    by_cases hj : i < j
    · rw [hleft _ hj]
      omega
    · have ht := hright (i-j) (by omega)
      rw [show j + (i-j) = i by omega] at ht
      rw [ht]
      omega
  have hb := count_terms hp hd u (fun z => z ∈ B)
  rw [show (univ.filter fun z => z ∈ B) = B by ext; simp] at hb
  have hdis : Disjoint (range l) (Ico j (j+s)) := by
    rw [disjoint_left]
    intro i hi hj'
    have := mem_range.mp hi
    have := mem_Ico.mp hj'
    omega
  have heq : ((range p).filter fun i => term u d i ∈ B) = range l ∪ Ico j (j+s) := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    by_cases hi : i < p
    · rw [hm i hi]
      omega
    · omega
  rw [heq, card_union_of_disjoint hdis, card_range, Nat.card_Ico] at hb
  have h : TwoBlocks B u d l (j-l) s (p-j-s) := by
    refine ⟨hl,by omega,hs,by omega,by omega,by omega,?_⟩
    intro i hi
    rw [hm i hi]
    omega
  rcases le_total (j-l) (p-j-s) with hle|hle
  · exact ⟨_,_,_,_,_,h,hle⟩
  · exact ⟨_,_,_,_,_,h.rotate,hle⟩

theorem TwoBlocks.one_gap (hp : p.Prime) (hd : d ≠ 0) (h : TwoBlocks B u d l 1 s w) :
    SingleHole B := by
  have ⟨hl,_,hs,hw,hlen,hn,hm⟩ := h
  have hin (i) (hi : i ≤ B.card) (hne : i ≠ l) : term u d i ∈ B :=
    (hm i (by omega)).mpr (by omega)
  have hout (b) (hb : b ∈ B) : ∃ i ≤ B.card, i ≠ l ∧ term u d i = b := by
    obtain ⟨i,hi,rfl⟩ := term_index hp hd u b
    have := (hm i hi).mp hb
    exact ⟨i, by omega, by omega, rfl⟩
  by_cases hle : B.card ≤ 2*l
  · refine ⟨u,d,l,hd,hle,by omega,?_⟩
    ext b
    constructor
    · intro hb
      obtain ⟨i,hi,hne,rfl⟩ := hout b hb
      exact mem_image.mpr ⟨i, mem_erase.mpr ⟨hne,mem_range.mpr (by omega)⟩,rfl⟩
    · intro hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      exact hin i (Nat.le_of_lt_succ (mem_range.mp hi)) hne
  · have rev (i) (hi : i ≤ B.card) :
        term (term u d B.card) (-d) i = term u d (B.card-i) := by
      simp only [term, Nat.cast_sub hi, sub_mul, mul_neg]
      abel
    refine ⟨term u d B.card,-d,s,neg_ne_zero.mpr hd,by omega,by omega,?_⟩
    ext b
    constructor
    · intro hb
      obtain ⟨i,hi,hne,rfl⟩ := hout b hb
      exact mem_image.mpr ⟨B.card-i, mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩, by
        rw [rev _ (by omega), show B.card-(B.card-i)=i by omega]⟩
    · intro hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [rev i hi']
      exact hin _ (by omega) (by omega)

end Ouyang
