module

public import Ouyang.DoubleBonus

/-! Büyük yardımcı kümelerde katman başına bütün azalmanın kullanılması. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p k t s : ℕ} {B Q : Finset (ZMod p)}

theorem Peels.scaled (hp : p.Prime) (hb : B.Nonempty) (h₀ : (0 : ZMod p) ∈ Q)
    (hs : 1 ≤ s) (hq : s+2 ≤ Q.card) (h : Peels B Q) (hk : (B+Q).card ≤ B.card+k) :
    2*s*p ≤ 2*s*B.card+(k+s)^2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hne : Q.Nonempty := ⟨_,h₀⟩
  induction k using Nat.strong_induction_on generalizing B with
  | ind k ih =>
    by_cases hk' : k < s
    · have hcd := ZMod.cauchy_davenport hp hb hne
      have hle : p ≤ B.card+k := by omega
      nlinarith [Nat.mul_le_mul_left (2*s) hle]
    have hsub : B ⊆ B+Q := fun b hb => mem_add.mpr ⟨b,hb,0,h₀,add_zero b⟩
    have hsub' : B+Q ⊆ B+Q+Q := fun b hb => mem_add.mpr ⟨b,hb,0,h₀,add_zero b⟩
    have hle : (B+Q+Q).card ≤ (B+Q).card+(k-s) := by
      by_contra! hbad
      have hz := card_sdiff_of_subset hsub'
      have hn := card_erase_of_mem h₀
      have hcd := ZMod.cauchy_davenport hp
        (show ((B+Q+Q) \ (B+Q)).Nonempty from card_pos.mp (by omega))
        (show (Q.erase 0).Nonempty from card_pos.mp (by omega)).neg
      have hupper := hcd.trans (card_le_card h)
      rw [card_neg,card_sdiff_of_subset hsub] at hupper
      have hu := card_le_univ (B+Q)
      rw [ZMod.card] at hu
      have hpos := hp.pos
      have := hb.card_pos
      omega
    have ht := ih (k-s) (by omega) (hb.add hne) h.next hle
    rw [Nat.sub_add_cancel (by omega : s ≤ k)] at ht
    nlinarith only [ht,Nat.mul_le_mul_left (2*s) hk, Nat.zero_le (s*s)]

theorem scaled_partner (hp : p.Prime) (hb : B.Nonempty) (h : Partner B Q t)
    (hmin : ∀ U, Partner B U t → Q.card ≤ U.card) (hs : 1 ≤ s) (hq : s+2 ≤ Q.card) :
    2*s*p ≤ 2*s*B.card+(Q.card+t+s)^2 := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < Q.card by omega)
  let V := shifted Q (-u)
  have hv : V.card=Q.card := shifted_card _ _
  have hv' : Partner B V t := (shifted_partner B Q t (-u)).mpr h
  have h₀ : (0 : ZMod p) ∈ V := mem_image.mpr ⟨_,hu,add_neg_cancel u⟩
  have hmin' (U) (hu : Partner B U t) : V.card ≤ U.card := hv ▸ hmin U hu
  have hsub := partner_slice hv' hmin' h₀
  have hpeel : Peels B V := by
    rw [show shifted (B+V) 0 = B+V by simp [shifted],
      show shifted B 0 = B by simp [shifted]] at hsub
    exact hsub
  have hh := hv'.2.1
  exact Peels.scaled hp hb h₀ hs (by omega) hpeel (k := Q.card+t) (by omega)

theorem scaled_growth (hp : p.Prime) (hb : B.Nonempty) (hr : B.card+123 ≤ p)
    (ht : t ≤ 23) (hno : ∀ d : ZMod p, d ≠ 0 → t+7 ≤ loss B B d) :
    PairGrowth B (t+1) := by
  intro Q hQ
  by_contra! hsmall
  obtain ⟨V,hv,hmin⟩ := small_partner
    (show Partner B Q t from ⟨hQ,by omega,by omega⟩)
  have hsize := partner_size hp hb hv hmin
  have hlow : 7 ≤ V.card := by
    obtain ⟨u,hu,v,hv',hne⟩ := one_lt_card.mp hv.1
    have hsub : ({u,v} : Finset (ZMod p)) ⊆ V := by simp [insert_subset_iff,hu,hv']
    have hle := (card_le_card (Finset.add_subset_add_left (s := B) hsub)).trans hv.2.1
    rw [card_pair_growth] at hle
    have := hno _ (sub_ne_zero.mpr hne)
    omega
  let s := V.card-2
  have hs : 5 ≤ s := by unfold s;omega
  have hs' : s ≤ 24 := by unfold s;omega
  have hcap := scaled_partner hp hb hv hmin (show 1 ≤ s by omega) (by unfold s;omega)
  have hm := Nat.mul_le_mul_left (2*s) hr
  have hsq := Nat.pow_le_pow_left (show V.card+t+s ≤ 2*s+25 by unfold s;omega) 2
  have hgap : (2*s+25)^2 < 246*s := by
    have hp' := Nat.mul_le_mul_left s hs'
    nlinarith [Nat.mul_le_mul_right (s-5) hs',congrArg (fun a => a*s) (Nat.sub_add_cancel hs)]
  nlinarith only [hcap,hm,hsq,hgap]

end Ouyang
