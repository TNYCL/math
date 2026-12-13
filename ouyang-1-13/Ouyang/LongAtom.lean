module

public import Ouyang.Davenport

/-!
Toplam kümesindeki artış küçükse, kaybı da küçük olan bir doğrultu vardır.
İki elemanlı ortakları da kapsayan Davenport dönüşümü.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p t : ℕ} {B Q : Finset (ZMod p)}

/-- Toplamı B'den en çok |Q|+t kadar büyük olan, iki tarafta da
en az iki eleman bırakan bir yardımcı küme. -/
def Partner (B Q : Finset (ZMod p)) (t : ℕ) : Prop :=
  2 ≤ Q.card ∧ (B+Q).card ≤ B.card+Q.card+t ∧ (B+Q).card+2 ≤ p

theorem small_partner (h : Partner B Q t) :
    ∃ V, Partner B V t ∧ ∀ U, Partner B U t → V.card ≤ U.card := by
  classical
  have hex : ∃ n, ∃ V, Partner B V t ∧ V.card = n := ⟨_,Q,h,rfl⟩
  obtain ⟨V,hv,he⟩ := Nat.find_spec hex
  exact ⟨V,hv,fun U hu => he ▸ Nat.find_min' hex ⟨U,hu,rfl⟩⟩

theorem partner_dual (hp : p.Prime) (h : Partner B Q t)
    (hmin : ∀ U, Partner B U t → Q.card ≤ U.card) : (B+Q).card + Q.card ≤ p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let V := -((B+Q)ᶜ)
  have hv : V.card = p-(B+Q).card := by unfold V; rw [card_neg,card_compl,ZMod.card]
  have hs : B + V ⊆ (-Q)ᶜ := by
    intro d hd
    obtain ⟨b,hb,v,hv,rfl⟩ := mem_add.mp hd
    obtain ⟨a,ha,rfl⟩ := mem_neg.mp hv
    apply mem_compl.mpr
    intro hq
    obtain ⟨q,hq,he⟩ := mem_neg.mp hq
    have hq' : q = -(b + -a) := by rw [← he,neg_neg]
    exact mem_compl.mp ha (mem_add.mpr ⟨b,hb,q,hq,by rw [hq']; abel⟩)
  have hl := card_le_card hs
  rw [card_compl, ZMod.card, card_neg] at hl
  have hq := card_le_univ Q
  rw [ZMod.card] at hq
  obtain ⟨h₂,hsize,hcap⟩ := h
  have := hmin V ⟨by omega,by omega,by omega⟩
  omega

/-- Davenport dönüşümünde atılan noktalara ait küçük toplam kümesi. -/
theorem partner_slice (h : Partner B Q t)
    (hmin : ∀ U, Partner B U t → Q.card ≤ U.card)
    {u : ZMod p} (hu : u ∈ Q) :
    ((B+Q+Q) \ shifted (B+Q) u) + (-(Q.erase u)) ⊆ (B+Q) \ shifted B u := by
  let D := B+Q
  let Z := (D+Q) \ shifted D u
  have ⟨h₂,hsize,hcap⟩ := h
  have hs : Z + (-(Q.erase u)) ⊆ D \ shifted B u := by
    intro a ha
    obtain ⟨z,hz,v,hv,rfl⟩ := mem_add.mp ha
    obtain ⟨b,hb',rfl⟩ := mem_neg.mp hv
    obtain ⟨hne,hb'⟩ := mem_erase.mp hb'
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    have hu' : u ∈ keep B Q z := mem_filter.mpr
      ⟨hu,fun he => hz' (mem_image.mpr ⟨_,he,sub_add_cancel _ _⟩)⟩
    rw [← sub_eq_add_neg]
    refine mem_sdiff.mpr ⟨?_,fun hm => keep_disjoint B Q z hb' (shifted_subset_add hu' hm)⟩
    by_contra hnot
    have hv : b ∈ keep B Q z := mem_filter.mpr ⟨hb',hnot⟩
    have hcard : 2 ≤ (keep B Q z).card := one_lt_card.mpr ⟨_,hv,_,hu',hne⟩
    have hkeep := keep_subset B Q z
    have hsum := card_sdiff_add_card_eq_card hkeep
    have hg := keep_growth B Q z
    have hsub := card_le_card (Finset.add_subset_add_left (s := B) hkeep)
    have hle := hmin _ ⟨hcard,by omega,by omega⟩
    have he := eq_of_subset_of_card_le hkeep hle
    obtain ⟨y,hy,q,hq,rfl⟩ := mem_add.mp hz
    have hq' : q ∈ keep B Q (y+q) := by rwa [he]
    exact (mem_filter.mp hq').2 (by simpa)
  exact hs

/-- En küçük yardımcı kümenin büyüklüğü en çok t+3'tür. -/
theorem partner_size (hp : p.Prime) (hb : B.Nonempty) (h : Partner B Q t)
    (hmin : ∀ U, Partner B U t → Q.card ≤ U.card) : Q.card ≤ t+3 := by
  let D := B+Q
  have hdual : D.card + Q.card ≤ p := partner_dual hp h hmin
  have ⟨h₂,hsize,hcap⟩ := h
  have hq : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := hq
  let Z := (D+Q) \ shifted D u
  have hlow : Q.card ≤ Z.card + 1 := by
    have h₀ := ZMod.cauchy_davenport hp (hb.add (show Q.Nonempty from ⟨u,hu⟩))
      (show Q.Nonempty from ⟨u,hu⟩)
    have hZ : Z.card + D.card = (D+Q).card := by
      have he := card_sdiff_add_card_eq_card (shifted_subset_add (P := D) hu)
      rwa [shifted_card] at he
    change min p (D.card+Q.card-1) ≤ (D+Q).card at h₀
    omega
  have hs := partner_slice h hmin hu
  have hcard := card_erase_of_mem hu
  have hcd := (ZMod.cauchy_davenport hp (show Z.Nonempty from card_pos.mp (by omega))
    (show (Q.erase u).Nonempty from card_pos.mp (by omega)).neg).trans (card_le_card hs)
  rw [card_neg,card_sdiff_of_subset (shifted_subset_add (P := B) hu),shifted_card] at hcd
  have hs' : D.card ≤ B.card + Q.card + t := hsize
  omega

theorem direction_of_partner (hp : p.Prime) (hb : B.Nonempty) (h : Partner B Q t) :
    ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 2*t+3 := by
  obtain ⟨V,hv,hmin⟩ := small_partner h
  have hsize := partner_size hp hb hv hmin
  obtain ⟨h₂,hg,_⟩ := hv
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp h₂
  have hsub : ({u,v} : Finset (ZMod p)) ⊆ V := by simp [insert_subset_iff,hu,hv]
  have hle := card_le_card (Finset.add_subset_add_left (s := B) hsub)
  rw [card_pair_growth] at hle
  exact ⟨u-v, sub_ne_zero.mpr hne, by omega⟩

theorem growth_of_no_direction (hp : p.Prime) (hb : B.Nonempty) (hQ : 2 ≤ Q.card)
    (hno : ∀ d : ZMod p, d ≠ 0 → 2*t+4 ≤ loss B B d) :
    min (p-1) (B.card+Q.card+t+1) ≤ (B+Q).card := by
  by_contra! h
  obtain ⟨d,hd,hl⟩ := direction_of_partner hp hb
    (show Partner B Q t from ⟨hQ, by omega, by omega⟩)
  have := hno d hd
  omega

end Ouyang
