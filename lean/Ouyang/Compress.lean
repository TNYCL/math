module

public import Ouyang.ShortPartner

/-! Compress the occupied runs in one direction together with their starting points. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p k m L : ℕ} {X B : Finset (ZMod p)} {u d e : ZMod p}

/-- Every element has a run start at most |B| steps behind it. -/
theorem run_cover (hp : p.Prime) (hd : d ≠ 0) (hsize : B.card < p)
    {b : ZMod p} (hb : b ∈ B) :
    ∃ a ∈ B \ shifted B d, ∃ i ≤ B.card, term a d i = b := by
  let z (i : ℕ) := term b (-d) i
  have hex : ∃ i : ℕ, i ≤ B.card ∧ z i ∉ B := by
    by_contra! h
    have hsub : (range (B.card+1)).image z ⊆ B := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact h i (Nat.le_of_lt_succ (mem_range.mp hi))
    have hi : Set.InjOn z ↑(range (B.card+1)) := by
      intro i hi j hj he
      exact term_inj hp (neg_ne_zero.mpr hd)
        (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hsize)
        (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) hsize) he
    have := card_le_card hsub
    rw [card_image_of_injOn hi,card_range] at this
    omega
  classical
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro he
    have ha := (Nat.find_spec hex).2
    rw [he] at ha
    exact ha (by simpa [z,term_start] using hb))
  have h₁ := Nat.find_spec hex
  rw [hi] at h₁
  have h₂ : z i ∈ B := by
    by_contra h
    have := Nat.find_min' hex (show i ≤ B.card ∧ z i ∉ B from ⟨by omega,h⟩)
    omega
  refine ⟨z i,mem_sdiff.mpr ⟨h₂,?_⟩,i,by omega,?_⟩
  · intro h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    have hs : z (i+1) = a := by
      change term b (-d) (i+1) = a
      rw [term_next,← show a+d = term b (-d) i from he]
      abel
    exact h₁.2 (hs.symm ▸ ha)
  · simp [z,term]

private theorem scale_term {a : ZMod p} {i j t : ℕ}
    (he : (t : ZMod p)*e = d) (ha : term u e i = a) :
    term u e (i+j*t) = term a d j := by
  rw [term_add,ha,Nat.cast_mul,mul_assoc,he]
  rfl

theorem compress_starts (hp : p.Prime) (hd : d ≠ 0) (hsize : B.card < p) (hb : B.Nonempty)
    (hk : 2 ≤ k) (hm : k^(loss B B d-1) ≤ m) (hmp : m < p) :
    ∃ (u e : ZMod p) (t : ℕ), e ≠ 0 ∧ 1 ≤ t ∧ t ≤ m ∧ (t : ZMod p)*e = d ∧
    ∀ b ∈ B, ∃ i ≤ 2*((p-1)/k)+B.card*m, term u e i = b := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨a,ha,_⟩ := run_cover hp hd hsize hb
  obtain ⟨u,e,t,he,ht,htm,heq,hstarts⟩ := short_progression hp hk
    (show (B \ shifted B d).Nonempty from ⟨a,ha⟩) (by rw [loss_reverse]; exact hm) hmp hd
  refine ⟨u,e,t,he,ht,htm,heq,?_⟩
  intro b hb
  obtain ⟨a,ha,j,hj,rfl⟩ := run_cover hp hd hsize hb
  obtain ⟨i,hi,h₀⟩ := hstarts a ha
  exact ⟨i+j*t,Nat.add_le_add hi (Nat.mul_le_mul hj htm),scale_term heq h₀⟩

theorem cut_by_runs (hp : p.Prime) (hd : d ≠ 0) (he : e ≠ 0) (hx : X.card < p)
    (hL : L < p) {t : ℕ} (heq : (t : ZMod p)*e = d)
    (hspan : ∀ b ∈ B, ∃ i ≤ L, term u e i = b)
    (hsmall : loss X X d * (L+X.card*t) < p) : Rectifiable X B := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply rectifiable_of_cut hp he hL hspan
  by_contra! hfull
  have hsub : univ ⊆ (X \ shifted X d) + (range (L+X.card*t)).image (term u e) := by
    intro z _
    obtain ⟨x,hx',i,hi,he'⟩ := hfull z
    obtain ⟨a,ha,j,hj,rfl⟩ := run_cover hp hd hx hx'
    refine mem_add.mpr ⟨a,ha,_,mem_image.mpr ⟨i+j*t,mem_range.mpr
      (Nat.add_lt_add_of_lt_of_le hi (Nat.mul_le_mul_right t hj)),rfl⟩,?_⟩
    rw [scale_term heq rfl,← he']
    unfold term
    abel
  have hc := (card_le_card hsub).trans card_add_le
  have hle := hc.trans (Nat.mul_le_mul_left _ card_image_le)
  rw [card_univ,ZMod.card,card_range,loss_reverse] at hle
  omega

end Ouyang
