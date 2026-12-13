module

public import Ouyang.SixScale

/-! Fit a small auxiliary set inside one short interval. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p k : ℕ} {B Q : Finset (ZMod p)} {d e : ZMod p}

private theorem reduced_loss (h₀ : loss B B (6*e) ≤ 3)
    {z m : ℤ} (hz : loss B B (z*e) ≤ k)
    (hm : ∃ i : ℤ, i.natAbs ≤ 3 ∧ (m = z-6*i ∨ m = 6*i-z)) :
    loss B B (m*e) ≤ k+9 := by
  obtain ⟨i,hi,h⟩ := hm
  have hh := (self_loss_int B (6*e) i).trans (Nat.mul_le_mul hi h₀)
  have hr := self_loss_add B (z*e) (-(i*(6*e)))
  rw [loss_self_neg] at hr
  rcases h with rfl|rfl
  · rw [show ((z-6*i : ℤ) : ZMod p)*e = z*e + -(i*(6*e)) by push_cast;ring]
    omega
  · rw [show ((6*i-z : ℤ) : ZMod p)*e = -(z*e + -(i*(6*e))) by push_cast;ring,
      loss_self_neg]
    omega

theorem choose_scale (hk : k ≤ 7) (h₀ : loss B B (6*e) ≤ 3)
    {f : ZMod p → ℤ}
    (hf : ∀ v ∈ Q, ∀ u ∈ Q, Sixth k (f v-f u) ∧
      loss B B (((f v-f u : ℤ) : ZMod p)*e) ≤ k) :
    ∃ m t : ℕ, 1 ≤ m ∧ 1 ≤ t ∧ t ≤ 3 ∧ t*m = 6 ∧
      loss B B (m*e) ≤ k+9 ∧ ∀ v ∈ Q, ∀ u ∈ Q, (m : ℤ) ∣ f v-f u := by
  by_cases h₁ : ∃ v ∈ Q, ∃ u ∈ Q, (f v-f u)%2 ≠ 0
  · obtain ⟨v,hv,u,hu,hvu⟩ := h₁
    obtain ⟨hs,hl⟩ := hf v hv u hu
    unfold Sixth at hs
    have hm : ∃ i : ℤ, i.natAbs ≤ 3 ∧
        ((3 : ℤ) = f v-f u-6*i ∨ (3 : ℤ) = 6*i-(f v-f u)) := by
      by_cases hh : 0 ≤ f v-f u
      · exact ⟨(f v-f u)/6,by omega,Or.inl (by omega)⟩
      · exact ⟨(f v-f u+3)/6,by omega,Or.inr (by omega)⟩
    refine ⟨3,2,by decide,by decide,by decide,by decide,?_,?_⟩
    · simpa using reduced_loss h₀ hl hm
    · have hdiv (a) (ha : a ∈ Q) : (f a-f u)%3=0 := by
        have hx := (hf a ha u hu).1
        have hy := (hf a ha v hv).1
        unfold Sixth at hx hy
        omega
      intro a ha b hb
      have := hdiv a ha
      have := hdiv b hb
      norm_num
      omega
  push Not at h₁
  by_cases h₂ : ∃ v ∈ Q, ∃ u ∈ Q, (f v-f u)%3 ≠ 0
  · obtain ⟨v,hv,u,hu,hvu⟩ := h₂
    obtain ⟨hs,hl⟩ := hf v hv u hu
    unfold Sixth at hs
    have hm : ∃ i : ℤ, i.natAbs ≤ 3 ∧
        ((2 : ℤ) = f v-f u-6*i ∨ (2 : ℤ) = 6*i-(f v-f u)) := by
      refine ⟨(f v-f u+3)/6,by omega,?_⟩
      omega
    refine ⟨2,3,by decide,by decide,by decide,by decide,?_,?_⟩
    · simpa using reduced_loss h₀ hl hm
    · intro a ha b hb
      have := h₁ a ha b hb
      norm_num
      omega
  push Not at h₂
  refine ⟨6,1,by decide,by decide,by decide,by decide,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using (h₀.trans (by omega : 3 ≤ k+9))
  · intro a ha b hb
    have := h₁ a ha b hb
    have := h₂ a ha b hb
    norm_num
    omega

/-- A progression with both endpoints occupied. -/
def Enclosed (Q : Finset (ZMod p)) (u d : ZMod p) (L : ℕ) : Prop :=
  d ≠ 0 ∧ u ∈ Q ∧ term u d L ∈ Q ∧ ∀ v ∈ Q, ∃ i ≤ L, term u d i = v

theorem four_enclosed (hp : p.Prime) (hbig : 3*B.card ≤ p) (hn : 60 ≤ B.card)
    (h : FourPartner B Q) (hsize : Q.card ≤ 6) :
    ∃ u d : ZMod p, ∃ L t : ℕ, Enclosed Q u d L ∧
      1 ≤ t ∧ t ≤ 3 ∧ L ≤ t*(Q.card+1) ∧
      loss B B d ≤ Q.card+10 ∧ loss B B (t*d) ≤ 3 := by
  let : Fact p.Prime := ⟨hp⟩
  have ⟨hq,hs,hc⟩ := h
  have hne : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨d,hd,hl⟩ := direction_of_small_sum (B := B) hp
    (card_pos.mp (by omega)) (by omega) (Q := Q) (by omega) hs (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    have hh := (ZMod.natCast_eq_zero_iff 6 p).mp
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) (by omega : 6 < p))
      (hh (by simpa using h))
  let e := d/6
  have he : 6*e=d := mul_div_cancel₀ d h6
  obtain ⟨f,hf⟩ := sixth_lift (k := Q.card+1) hp (by omega) (B := B) (by omega)
    (by omega) hd he hl hne (fun _ hv _ hu => h.loss_le hv hu)
  obtain ⟨m,t,hm,ht,ht',heq,hloss,hdiv⟩ :=
    choose_scale (k := Q.card+1) (Q := Q) (f := f) (e := e) (B := B) (by omega)
      (by rwa [he]) (fun v hv u hu =>
        ⟨(hf _ hv _ hu).1,by rw [(hf _ hv _ hu).2];exact h.loss_le hv hu⟩)
  obtain ⟨u,hu,hmin⟩ := exists_min_image Q f hne
  obtain ⟨v,hv,hmax⟩ := exists_max_image Q f hne
  have hidx (a) (ha : a ∈ Q) :
      ∃ i : ℕ, (m : ℤ)*i = f a-f u ∧ term u (m*e) i = a := by
    obtain ⟨j,hj⟩ := hdiv a ha u hu
    have hj' : 0 ≤ j := nonneg_of_mul_nonneg_right (hj ▸ sub_nonneg.mpr (hmin _ ha))
      (by omega : (0 : ℤ) < m)
    refine ⟨j.toNat,by rw [Int.toNat_of_nonneg hj',← hj],?_⟩
    have hee := (hf _ ha _ hu).2
    rw [hj,Int.cast_mul,Int.cast_natCast] at hee
    rw [term,show (j.toNat : ZMod p) = (j : ZMod p) by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hj']]
    rw [show (j : ZMod p)*(m*e) = m*j*e by ring,hee];abel
  obtain ⟨L,hL,hLv⟩ := hidx v hv
  have hm' : (t : ZMod p)*(m*e) = d := by
    rw [← mul_assoc,← Nat.cast_mul,heq];simpa using he
  have hd' : (m : ZMod p)*e ≠ 0 := by intro h₀;rw [h₀,mul_zero] at hm';exact hd hm'.symm
  refine ⟨u,m*e,L,t,⟨hd',hu,hLv.symm ▸ hv,?_⟩,ht,ht',?_,hloss,by rwa [hm']⟩
  · intro a ha
    obtain ⟨i,hi,hai⟩ := hidx a ha
    have hle : (m : ℤ)*i ≤ (m : ℤ)*L := by rw [hi,hL];have := hmax _ ha;omega
    exact ⟨i,by have := le_of_mul_le_mul_left hle (by omega : (0 : ℤ) < m);omega,hai⟩
  · have hle := (hf _ hv _ hu).1.1
    have hle' : m*L ≤ 6*(Q.card+1) := by
      have : (m : ℤ)*L ≤ 6*(Q.card+1 : ℤ) := by rw [hL];omega
      exact_mod_cast this
    apply Nat.le_of_mul_le_mul_left _ hm
    rwa [← Nat.mul_assoc,Nat.mul_comm m t,heq]

end Ouyang
