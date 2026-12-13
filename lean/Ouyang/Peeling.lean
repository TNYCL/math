module

public import Ouyang.ManyHoles

/-!
Layer contraction starting at the second neighbourhood, following Hamidoune, Serra and Zémor.
At each step we bound the remaining region directly.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p k t : ℕ} {B Q : Finset (ZMod p)}

/-- A nonzero backward step from the second layer leads to the first layer. -/
def Peels (B Q : Finset (ZMod p)) :=
  ((B+Q+Q) \ (B+Q)) + (-(Q.erase 0)) ⊆ (B+Q) \ B

theorem Peels.next (h : Peels B Q) : Peels (B+Q) Q := by
  intro a ha
  obtain ⟨z,hz,v,hv,rfl⟩ := mem_add.mp ha
  obtain ⟨u,hu,rfl⟩ := mem_neg.mp hv
  obtain ⟨hz,hout⟩ := mem_sdiff.mp hz
  obtain ⟨y,hy,w,hw,rfl⟩ := mem_add.mp hz
  have hym : y ∈ (B+Q+Q) \ (B+Q) :=
    mem_sdiff.mpr ⟨hy,fun hh => hout (mem_add.mpr ⟨y,hh,w,hw,rfl⟩)⟩
  have hpred := mem_sdiff.mp (h (mem_add.mpr ⟨y,hym,-u,mem_neg.mpr ⟨u,hu,rfl⟩,rfl⟩))
  refine mem_sdiff.mpr ⟨mem_add.mpr ⟨_,hpred.1,w,hw,by abel⟩,?_⟩
  intro hm
  exact hout (mem_add.mpr ⟨_,hm,u,(mem_erase.mp hu).2,by abel⟩)

theorem Peels.capacity (hp : p.Prime) (hb : B.Nonempty) (h₀ : (0 : ZMod p) ∈ Q)
    (hq : 3 ≤ Q.card) (h : Peels B Q) (hk : (B+Q).card ≤ B.card+k) :
    2*p ≤ 2*B.card+k*(k+1) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hne : Q.Nonempty := ⟨_,h₀⟩
  induction k generalizing B with
  | zero =>
    have hle := ZMod.cauchy_davenport hp hb hne
    omega
  | succ k ih =>
    have hsub : B ⊆ B+Q := fun b h => mem_add.mpr ⟨b,h,0,h₀,add_zero b⟩
    have hsub' : B+Q ⊆ B+Q+Q := fun b h => mem_add.mpr ⟨b,h,0,h₀,add_zero b⟩
    have hle : (B+Q+Q).card ≤ (B+Q).card+k := by
      by_contra! hbad
      have hz := card_sdiff_of_subset hsub'
      have hn := card_erase_of_mem h₀
      have hcd := ZMod.cauchy_davenport hp
        (show ((B+Q+Q) \ (B+Q)).Nonempty from card_pos.mp (by omega))
        (show (Q.erase 0).Nonempty from card_pos.mp (by omega)).neg
      have hs := hcd.trans (card_le_card h)
      rw [card_neg,card_sdiff_of_subset hsub] at hs
      clear hcd
      have hu := card_le_univ (B+Q)
      rw [ZMod.card] at hu
      have hpos := hp.pos
      have := hb.card_pos
      have hn' : k+1 ≤ ((B+Q+Q) \ (B+Q)).card := by omega
      have hq' : 2 ≤ (Q.erase 0).card := by omega
      apply not_lt_of_ge hs
      rw [lt_min_iff]
      exact ⟨by omega, Nat.lt_sub_of_add_lt (by omega)⟩
    have ht := ih (hb.add hne) h.next hle
    nlinarith only [ht,hk]

theorem shifted_partner (B Q : Finset (ZMod p)) (t : ℕ) (d : ZMod p) :
    Partner B (shifted Q d) t ↔ Partner B Q t := by
  have he : (B + shifted Q d).card = (B+Q).card := by
    rw [shifted_singleton,← add_assoc,card_add_singleton]
  rw [Partner,Partner,shifted_card,he]

theorem partner_capacity (hp : p.Prime) (hb : B.Nonempty) (h : Partner B Q t)
    (hmin : ∀ U, Partner B U t → Q.card ≤ U.card) (hq : 3 ≤ Q.card) :
    2*p ≤ 2*B.card+(Q.card+t)*(Q.card+t+1) := by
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
  exact Peels.capacity hp hb h₀ (by omega) hpeel (k := Q.card+t) (by omega)

theorem advance_small (hp : p.Prime) (hb : B.Nonempty)
    (hbase : PairGrowth B t) (hroom : B.card+3*t+7 ≤ p) (ht : t ≤ 2)
    (hno : ∀ d : ZMod p, d ≠ 0 → t+3 ≤ loss B B d)
    (hlarge : 2*B.card+(3+t)*(3+t+1)<2*p) : PairGrowth B (t+1) := by
  intro Q hQ
  by_contra! h
  obtain ⟨V,hv,hmin⟩ := small_partner
    (show Partner B Q t from ⟨hQ,by omega,by omega⟩)
  have hsize := partner_size hp hb hv hmin
  have hv3 : V.card ≤ 3 := by
    by_contra! hlt
    have := sparse_partner_size hp hb hv hmin hbase hlt (by omega)
    omega
  have hv2 : V.card ≤ 2 := by
    by_contra! hlt
    have := partner_capacity hp hb hv hmin hlt
    rw [show V.card=3 by omega] at this
    omega
  have ⟨h₂,hg,hcap⟩ := hv
  obtain ⟨u,hu,v,hv',hne⟩ := one_lt_card.mp h₂
  have hsub : ({u,v} : Finset (ZMod p)) ⊆ V := by simp [insert_subset_iff,hu,hv']
  have hle := card_le_card (Finset.add_subset_add_left (s := B) hsub)
  rw [card_pair_growth] at hle
  have := hno _ (sub_ne_zero.mpr hne)
  omega

theorem exact_three (hp : p.Prime) (hb : B.Nonempty) (hroom : B.card+11 ≤ p)
    (hno : ∀ d : ZMod p, d ≠ 0 → 4 ≤ loss B B d) : PairGrowth B 2 := by
  have hg : PairGrowth B 1 := fun _ hq => growth_of_no_direction (t := 0) hp hb hq hno
  exact advance_small (t := 1) hp hb hg (by omega) (by decide) hno (by omega)

theorem exact_four (hp : p.Prime) (hb : B.Nonempty) (hroom : B.card+16 ≤ p)
    (hno : ∀ d : ZMod p, d ≠ 0 → 5 ≤ loss B B d) : PairGrowth B 3 := by
  have hg := exact_three hp hb (by omega) (fun d hd => (show 4 ≤ 5 by decide).trans (hno d hd))
  exact advance_small (t := 2) hp hb hg (by omega) (by decide) hno (by omega)

end Ouyang
