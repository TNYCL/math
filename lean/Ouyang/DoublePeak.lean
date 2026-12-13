module

public import Ouyang.Boost

/-! Sharp counting for the two-forbidden-cell transform when the intersection is full. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {X B Y : Finset (ZMod p)} {d : ZMod p}

private theorem flat_two_numeric {x y n L : ℕ} (hx : 2 < x) (hl : L+x=y+2)
    (hm : x*L+(x+x+2)*(x*y)+n*(x*(x+2)) ≤
      x*y+x*x*L+p*(x*(x+2))+n*(2*(x+x))) :
    (x+y+n)*(x+2)+2 ≤ p*(x+2)+5*x+4*n := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x by omega)
  nlinarith only [hm,congrArg (fun k => x*x*k) hl,congrArg (fun k => x*k) hl]

theorem full_two (hp : p.Prime) (hb : B.Nonempty) (hx : 2 < X.card)
    (hy : X.card ≤ Y.card) (hfull : X.card*(p-Y.card)+4 ≤ p)
    (h : ∀ b ∈ B, hits X Y b ≤ 2) :
    (X.card + Y.card + B.card)*(X.card+2)+2 ≤ p*(X.card+2)+5*X.card+4*B.card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨R,hr,hr'⟩ := full_peaks X Y hfull
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
  let L := Y.card+2-X.card
  have hl : L+X.card=Y.card+2 := by unfold L; omega
  have hupper := moment_upper hp hb h hx ⟨z,hr' z hz⟩ hl
  have hw := weight_sum 2 (hits_le X Y) (le_refl _)
  have hwB := weight_on_rows h hx.le
  rw [← sum_add_sum_compl B (fun v => weight 2 X.card X.card (hits X Y v))] at hw
  exact flat_two_numeric hx hl (by omega)

theorem flat_shift (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hbig : 8192 ≤ p) (hsmall : X.card ≤ 33) (hd : loss B B d < B.card) :
    (4+loss X X d)*(X.card+loss X X d+2)+2+4*loss B B d ≤
      loss B B d*(X.card+loss X X d+2)+5*(X.card+loss X X d)+4*B.card := by
  let C := B.filter fun b => b+d ∈ B
  let U := shifted X d ∪ X
  have hc : C.card+loss B B d=B.card := hits_loss B B d
  have hu : X.card+loss X X d=U.card := by rw [Nat.add_comm]; exact card_sdiff_add_card _ _
  have hh : U.card ≤ 66 := by have := hits_loss X X d; omega
  have hfull : U.card*(p-Y.card)+4 ≤ p := by
    have := Nat.mul_le_mul hh (show p-Y.card ≤ 62 by omega)
    omega
  have hpairs (b) (hb : b ∈ C) : hits U Y b ≤ 2 := by
    obtain ⟨hb,hbd⟩ := mem_filter.mp hb
    have h₁ : hits X Y b ≤ 1 := h b hb
    have h₂ : hits X Y (b+d) ≤ 1 := h _ hbd
    have hshift : shifted U b = shifted X (b+d) ∪ shifted X b := by
      unfold U
      rw [shifted_singleton,union_add,shifted_singleton X d,add_assoc,
        singleton_add_singleton,add_comm d b,shifted_singleton,shifted_singleton]
    rw [hits_inter,hshift,union_inter_distrib_right]
    rw [hits_inter] at h₁ h₂
    exact (card_union_le _ _).trans (by omega)
  have hmul := full_two hp (card_pos.mp (by omega)) (by omega) (by omega) hfull hpairs
  rw [hu]
  have heq : U.card+Y.card+C.card+loss B B d = p+4+loss X X d := by omega
  nlinarith only [hmul,hc,congrArg (fun k => k*(U.card+2)) heq]

end Ouyang
