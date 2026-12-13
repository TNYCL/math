module

public import Ouyang.Finite

/-! A bound on directions from intersections of pairs of rows. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p r : ℕ} {X Y B D : Finset (ZMod p)}

theorem mass_quadratic (V : ZMod p → Finset (ZMod p)) (hsub : ∀ b ∈ B, V b ⊆ D)
    (hcard : ∀ b ∈ B, (V b).card = r) (hn : 1 ≤ B.card) :
    4 * B.card * (B.card * r) ≤ 4 * pairMass B V + D.card * (B.card * B.card) := by
  let j := (B.card-1)/2
  let k := B.card/2
  have he : j+k+1 = B.card := by unfold j k; omega
  have hj : k = j ∨ k = j+1 := by unfold j k; omega
  have hs : 2 * (j*(j+1)+k*(k+1)) ≤ B.card * B.card := by
    rw [← he]
    rcases hj with hj|hj <;> rw [hj] <;> nlinarith
  have hl := mass_lower V hsub hcard j
  have hr := mass_lower V hsub hcard k
  nlinarith only [hl,hr, Nat.mul_le_mul_left D.card hs,congrArg (fun t => t*(B.card*r)) he]

private theorem large_loss_mass (V : ZMod p → Finset (ZMod p))
    (hcard : ∀ b ∈ B, (V b).card = r)
    (hgap : ∀ b ∈ B, ∀ c ∈ B, loss X X (b-c) + (V b ∩ V c).card ≤ r+1)
    (hno : ∀ d : ZMod p, d ≠ 0 → X.card < 2 * loss X X d) :
    4 * pairMass B V + B.card * (B.card * (2*X.card+2)) + 2*B.card ≤
      B.card * (B.card * (4*(r+1))) + 2*B.card*X.card := by
  have hstep (b) (hb : b ∈ B) (c) (hc : c ∈ B) :
      4*(V b ∩ V c).card+(2*X.card+2)+(if b=c then 2 else 0) ≤
        4*(r+1)+(if b=c then 2*X.card else 0) := by
    by_cases he : b = c
    · subst c
      rw [inter_self,hcard b hb,ite_eq_left rfl,ite_eq_left rfl]
      omega
    · rw [ite_eq_right he,ite_eq_right he]
      have := hno _ (sub_ne_zero.mpr he)
      have := hgap b hb c hc
      omega
  have hs (b) (hb : b ∈ B) :
      4*(∑ c ∈ B, (V b ∩ V c).card)+B.card*(2*X.card+2)+2 ≤
        B.card*(4*(r+1))+2*X.card := by
    have ht := sum_le_sum (s := B) (hstep b hb)
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,sum_ite_eq,ite_eq_left hb] at ht
    nlinarith only [ht]
  have ht := sum_le_sum (s := B) hs
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
    sum_const,sum_const] at ht
  unfold pairMass
  simp only [smul_eq_mul] at ht
  nlinarith only [ht]

private theorem half_numeric {n x d M : ℕ} (hn : 4 ≤ n) (hx : n ≤ x)
    (he : d+4=x+n)
    (hl : 4*n*(n*(n-3)) ≤ 4*M+d*(n*n))
    (hu : 4*M+n*(n*(2*x+2))+2*n ≤ n*(n*(4*(n-3+1)))+2*n*x) : False := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hx
  have h₀ := Nat.sub_add_cancel (show 3 ≤ n by omega)
  have h₁ : n*n*(n-3)+n*n*3 = n*n*n := by
    rw [← Nat.left_distrib, h₀]
  have h₂ : n*n*a ≥ 2*n*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n (by omega))
  nlinarith only [hn,hl,hu,h₁,h₂,congrArg (fun t => t*(n*n)) he,
    congrArg (fun t => t*(n*n)) ha,congrArg (fun t => t*n) ha]

/-- In at least one direction half of X lies in its own translate. -/
theorem half_shift (hp : p.Prime) (hn : 4 ≤ B.card) (hx : B.card ≤ X.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y) :
    ∃ d : ZMod p, d ≠ 0 ∧ 2*loss X X d ≤ X.card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hd : Yᶜ.card+4=X.card+B.card := by rw [card_compl,ZMod.card]; omega
  have hm (b) (hb : b ∈ B) : loss X Yᶜ b ≤ 1 := by
    simp only [loss_filter, mem_compl, not_not]
    exact h b hb
  obtain ⟨V,hsub,hcard,hgap⟩ := uniform_gaps (r := B.card-3) (by omega : 1 ≤ X.card)
    (by omega) hm
  by_contra! hno
  exact half_numeric hn hx hd (mass_quadratic V hsub hcard (by omega))
    (large_loss_mass V hcard hgap hno)

end Ouyang
