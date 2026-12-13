module

public import Ouyang.HighProfile

/-! Two distinct translates of a smallest partner cannot share a pair. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p t : ℕ} {B Q V : Finset (ZMod p)}

theorem sparse_partner (hp : p.Prime) (h : Partner B Q t)
    (hmin : ∀ U, Partner B U t → Q.card ≤ U.card)
    (hg : ∀ U : Finset (ZMod p), 2 ≤ U.card →
      min (p-1) (B.card+U.card+t) ≤ (B+U).card) :
    ∀ d : ZMod p, d ≠ 0 → hits Q Q d ≤ 1 := by
  intro d hd
  rw [hits_inter,inter_comm]
  by_contra! hh
  let V := shifted Q d
  have hv : V.card = Q.card := shifted_card _ _
  have hv' : (B+V).card = (B+Q).card := by
    unfold V
    rw [shifted_singleton,← add_assoc,card_add_singleton]
  have hs := partner_dual hp h hmin
  have ⟨hq,hsmall,hcap⟩ := h
  have hlo := hg Q hq
  have hint : 2 ≤ (Q ∩ V).card := hh
  have hU : Q.card < (Q ∪ V).card := by
    have hh := ZMod.cauchy_davenport hp (show Q.Nonempty from card_pos.mp (by omega))
      (show ({0,d} : Finset (ZMod p)).Nonempty from ⟨0,by simp⟩)
    rw [card_pair hd.symm,shifted_pair,show shifted Q 0 = Q by simp [shifted]] at hh
    change Q.card < (Q ∪ shifted Q d).card
    have hn := hg Q hq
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

private theorem no_sparse_run (hs : ∀ d : ZMod p, d ≠ 0 → hits Q Q d ≤ 1)
    (hV : V ⊆ Q) (hv : 3 ≤ V.card) (d : ZMod p) : ¬OneRun V d := by
  rintro ⟨hd,hl⟩
  have hle : hits V V d ≤ hits Q Q d := by
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨hV (mem_filter.mp ha).1,hV (mem_filter.mp ha).2⟩
  have := hs d hd
  have := hits_loss V V d
  omega

private theorem sparse_neg (hs : ∀ d : ZMod p, d ≠ 0 → hits Q Q d ≤ 1)
    (hV : V ⊆ Q) (d : ZMod p) (hd : d ≠ 0) : hits (-V) (-V) d ≤ 1 := by
  apply le_trans _ (hs (-d) (neg_ne_zero.mpr hd))
  unfold hits
  apply card_le_card_of_injOn (fun a => -a)
  · intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    have hneg (z : ZMod p) (hz : z ∈ -V) : -z ∈ Q := by
      obtain ⟨w,hw,rfl⟩ := mem_neg.mp hz
      simpa using hV hw
    exact mem_filter.mpr ⟨hneg a ha,by simpa [neg_add,add_comm] using hneg (a+d) hb⟩
  · intro a _ b _ h
    exact neg_injective h

/--
With slack t a partner of at least four elements can have at most t+1 elements. Both
applications of Vosper exclude arithmetic progressions.
-/
theorem sparse_partner_size (hp : p.Prime) (hb : B.Nonempty) (h : Partner B Q t)
    (hmin : ∀ U, Partner B U t → Q.card ≤ U.card)
    (hg : ∀ U : Finset (ZMod p), 2 ≤ U.card →
      min (p-1) (B.card+U.card+t) ≤ (B+U).card) (hbig : 4 ≤ Q.card) :
    B.card+2*Q.card+t+1 ≤ p → Q.card ≤ t+1 := by
  intro hroom
  let D := B+Q
  have hs := sparse_partner hp h hmin hg
  have hdual : D.card+Q.card ≤ p := partner_dual hp h hmin
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < Q.card by omega)
  let Z := (D+Q) \ shifted D u
  have hD : 2 ≤ D.card := by
    have he := ZMod.cauchy_davenport hp hb (show Q.Nonempty from ⟨u,hu⟩)
    have := hb.card_pos
    change min p (B.card+Q.card-1) ≤ D.card at he
    omega
  have hsmall : D.card ≤ B.card+Q.card+t := h.2.1
  have hz : Q.card ≤ Z.card := by
    have hl := vosper_bound hp (by omega : 2 ≤ Q.card) hD
      (no_sparse_run hs (Subset.refl Q) (by omega))
    rw [add_comm Q D] at hl
    have he := card_sdiff_add_card_eq_card (shifted_subset_add (P := D) hu)
    rw [shifted_card] at he
    change Z.card+D.card = (D+Q).card at he
    omega
  have hv : (-(Q.erase u)).card+1 = Q.card := by rw [card_neg,card_erase_of_mem hu]; omega
  have hlog := vosper_bound hp (by omega : 2 ≤ (-(Q.erase u)).card)
    (by omega : 2 ≤ Z.card)
    (no_sparse_run (sparse_neg hs (erase_subset u Q)) (Subset.refl _) (by omega))
  rw [add_comm _ Z] at hlog
  have hhi := hlog.trans (card_le_card (partner_slice h hmin hu))
  rw [card_sdiff_of_subset (shifted_subset_add (P := B) hu),shifted_card] at hhi
  change min _ _ ≤ D.card-B.card at hhi
  omega

end Ouyang
