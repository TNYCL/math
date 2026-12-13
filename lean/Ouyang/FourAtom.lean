module

public import Ouyang.Peeling

/-! A smallest auxiliary set with at least four elements and a small sumset. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {B Q : Finset (ZMod p)}


def FourPartner (B Q : Finset (ZMod p)) : Prop :=
  4 ≤ Q.card ∧ (B+Q).card ≤ B.card+Q.card+1 ∧ (B+Q).card+4 ≤ p

theorem small_four_partner (h : FourPartner B Q) :
    ∃ V, FourPartner B V ∧ ∀ U, FourPartner B U → V.card ≤ U.card := by
  classical
  have hex : ∃ n, ∃ V, FourPartner B V ∧ V.card = n := ⟨_,Q,h,rfl⟩
  obtain ⟨V,hv,he⟩ := Nat.find_spec hex
  exact ⟨V,hv,fun U hu => he ▸ Nat.find_min' hex ⟨U,hu,rfl⟩⟩

theorem four_partner_dual (hp : p.Prime) (h : FourPartner B Q)
    (hmin : ∀ U, FourPartner B U → Q.card ≤ U.card) : (B+Q).card + Q.card ≤ p := by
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

variable {A T : Finset (ZMod p)}

theorem four_sparse (hp : p.Prime) (h : FourPartner B Q)
    (hmin : ∀ U, FourPartner B U → Q.card ≤ U.card)
    (hg : ∀ U : Finset (ZMod p), 3 ≤ U.card →
      min (p-3) (B.card+U.card+1) ≤ (B+U).card) :
    ∀ d : ZMod p, d ≠ 0 → hits Q Q d ≤ 3 := by
  intro d hd
  rw [hits_inter,inter_comm]
  by_contra! hh
  let V := shifted Q d
  have hv : V.card = Q.card := shifted_card _ _
  have hv' : (B+V).card = (B+Q).card := by
    unfold V
    rw [shifted_singleton,← add_assoc,card_add_singleton]
  have hs := four_partner_dual hp h hmin
  have ⟨hq,hsmall,hcap⟩ := h
  have hlo := hg Q (by omega)
  have hint : 4 ≤ (Q ∩ V).card := hh
  have hU : Q.card < (Q ∪ V).card := by
    have hh := ZMod.cauchy_davenport hp (show Q.Nonempty from card_pos.mp (by omega))
      (show ({0,d} : Finset (ZMod p)).Nonempty from ⟨0,by simp⟩)
    rw [card_pair hd.symm,shifted_pair,show shifted Q 0 = Q by simp [shifted]] at hh
    change Q.card < (Q ∪ shifted Q d).card

    omega
  have hsum := card_union_add_card_inter Q V
  have hright := card_union_add_card_inter (B+Q) (B+V)
  rw [← Finset.add_union] at hright
  have hsub : B+(Q ∩ V) ⊆ (B+Q) ∩ (B+V) :=
    subset_inter (Finset.add_subset_add_left inter_subset_left)
      (Finset.add_subset_add_left inter_subset_right)
  have hupp := card_le_card hsub
  have hun := hg (Q ∪ V) (by omega)
  have hin := hmin (Q ∩ V) ⟨hint,by omega,by omega⟩
  omega


theorem direction_of_small_sum (hp : p.Prime) (hb : B.Nonempty)
    (hroom : B.card+11 ≤ p) (hq : 2 ≤ Q.card)
    (hs : (B+Q).card ≤ B.card+Q.card+1) (hh : (B+Q).card+2 ≤ p) :
    ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 3 := by
  by_contra! h
  have := exact_three hp hb hroom h _ hq
  omega

theorem four_size (hp : p.Prime) (ho : Obstruction A B T) (hn : 9 ≤ B.card)
    (h : FourPartner B Q) (hmin : ∀ U, FourPartner B U → Q.card ≤ U.card) :
    Q.card ≤ 6 := by
  have hu := four_sparse hp h hmin (fun _ hv => strong_growth hp ho (by omega) hv)
  obtain ⟨hq,hs,hc⟩ := h
  have hlo := strong_growth hp ho (by omega) (Q := Q) (by omega)
  rw [add_comm B Q] at hs hc
  obtain ⟨d,hd,hl⟩ := direction_of_small_sum (B := Q) (Q := B) hp
    (card_pos.mp (by omega)) (by rw [add_comm B Q] at hlo;omega)
    (by omega) (by omega) (by omega)
  have := hu d hd
  have := hits_loss Q Q d
  omega

theorem FourPartner.loss_le (h : FourPartner B Q) {u v} (hu : u ∈ Q) (hv : v ∈ Q) :
    loss B B (u-v) ≤ Q.card+1 := by
  have hsub : ({u,v} : Finset (ZMod p)) ⊆ Q := by simp [insert_subset_iff,hu,hv]
  have hle := card_le_card (Finset.add_subset_add_left (s := B) hsub)
  rw [card_pair_growth] at hle
  have := h.2.1
  omega

end Ouyang
