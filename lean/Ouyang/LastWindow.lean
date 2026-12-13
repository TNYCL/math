module

public import Ouyang.DoublePeak

/-! Count only the final window in each translate. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p t L : ℕ} {B X : Finset (ZMod p)} {u d e : ZMod p}

/--
Take the largest index giving a sum. It either marks the start of a run of X or lies among the
final t indices, where no further step is possible.
-/
theorem cut_by_window (hp : p.Prime) (he : e ≠ 0) (ht : 1 ≤ t)
    (heq : (t : ZMod p)*e = d) (hL : L < p)
    (hspan : ∀ b ∈ B, ∃ i ≤ L, term u e i = b)
    (hsmall : loss X X d * L + X.card*t < p) : Rectifiable X B := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply rectifiable_of_cut hp he hL hspan
  by_contra! hfull
  let U := (X \ shifted X d) + (range L).image (term u e)
  let V := X+(Ico (L-t) L).image (term u e)
  have hsub : univ ⊆ U ∪ V := by
    intro z _
    classical
    let J := (range L).filter fun i => ∃ x ∈ X, x+term u e i = z
    have hj : J.Nonempty := by
      obtain ⟨x,hx,i,hi,he⟩ := hfull z
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,x,hx,he⟩⟩
    let i := J.max' hj
    have hm : i ∈ J := max'_mem J hj
    obtain ⟨hi,x,hx,hz⟩ := mem_filter.mp hm
    by_cases hlast : L ≤ i+t
    · exact mem_union_right _ (mem_add.mpr ⟨x,hx,_,mem_image.mpr
        ⟨i,mem_Ico.mpr ⟨by omega,mem_range.mp hi⟩,rfl⟩,hz⟩)
    apply mem_union_left
    refine mem_add.mpr ⟨x,mem_sdiff.mpr ⟨hx,?_⟩,_,mem_image.mpr ⟨i,hi,rfl⟩,hz⟩
    intro hprev
    obtain ⟨a,ha,hax⟩ := mem_image.mp hprev
    have hh : i+t ∈ J := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),a,ha,?_⟩
      rw [term_add,heq,← hz,← hax]
      abel
    have := show i+t ≤ i from le_max' J _ hh
    omega
  have hu : U.card ≤ loss X X d * L := by
    have hc := (card_add_le (s := X \ shifted X d) (t := (range L).image (term u e))).trans
      (Nat.mul_le_mul_left _ card_image_le)
    rwa [loss_reverse,card_range] at hc
  have hv : V.card ≤ X.card*t := by
    have hc := (card_add_le (s := X) (t := (Ico (L-t) L).image (term u e))).trans
      (Nat.mul_le_mul_left _ card_image_le)
    rw [Nat.card_Ico] at hc
    exact hc.trans (Nat.mul_le_mul_left _ (by omega))
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_univ,ZMod.card] at hle
  omega

theorem order_small (hp : p.Prime) (hbig : 49152 ≤ p)
    (hb : B.Nonempty) (hx : B.card ≤ X.card) (hxs : X.card ≤ 12)
    (hd : d ≠ 0) (hl : loss B B d ≤ 3) (hs : loss X X d ≤ 5) : Rectifiable X B := by
  have hm := Nat.pow_le_pow_right (by decide : 0 < 15)
    (show loss B B d-1 ≤ 2 by omega)
  obtain ⟨u,e,t,he,ht₁,ht,heq,hspan⟩ := compress_starts hp hd (by omega) hb
    (by decide : 2 ≤ 15) hm (by norm_num; omega)
  apply cut_by_window hp he ht₁ heq (by norm_num; omega) hspan
  have ht' := Nat.mul_le_mul hxs ht
  have h₁ := Nat.mul_le_mul_right (2*((p-1)/15)+B.card*15^2) hs
  norm_num at h₁ ht' ⊢
  omega

end Ouyang
