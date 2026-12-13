module

public import Ouyang.Ramp

/-! Two weight thresholds from a direction of slow variation. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p c k q j s : ℕ} [NeZero p] {X Y B : Finset (ZMod p)} {d : ZMod p}

/--
The intersection changes slowly near both the selected rows and the maximum value. The gain is
proportional to the growth parameter k.
-/
theorem slow_bound (hp : p.Prime) (hodd : 2 < p) (hb : B.Nonempty)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card + Y.card + B.card = p+4) (h : Avoids X B Y)
    (hpeak : ∃ z, hits X Y z = c) (hmax : ∀ z, hits X Y z ≤ c)
    (hd : d ≠ 0) (hstart : k ≤ loss B B d) (hs : loss X X d ≤ s)
    (hg : Expansion B q k) (hj : q ≤ 2*j) (hsize : q+1 ≤ p)
    (hst : s ≤ j*s) (hc : 1+j*s < c) :
    k * (c - (1+s+j*s)) < B.card := by
  let P := shifted B d \ B
  let R := below (fun b => c-hits X Y b) (j*s)
  have hR : q+1 ≤ R.card :=
    (show q+1 ≤ min p (1+2*j) by omega).trans (near_peak hp hodd hd hs hpeak j)
  have hP : P ⊆ Bᶜ := fun _ hu => mem_compl.mpr (mem_sdiff.mp hu).2
  have hlow (u) (hu : u ∈ P) : hits X Y u ≤ 1+s := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_sdiff.mp hu).1
    exact (hits_shift X Y b d).1.trans (Nat.add_le_add (h b hb) hs)
  have hhigh (u) (hu : u ∈ R) : c-j*s ≤ hits X Y u := by
    have h₀ : c - hits X Y u ≤ j*s := mem_below.mp hu
    omega
  have hout : R ⊆ Bᶜ := by
    intro u hu
    have h₀ := hhigh u hu
    exact mem_compl.mpr fun hmb => (show 1 < hits X Y u by omega).not_ge (h u hmb)
  have h₀ := bonus_bound hp hodd hb hx hy he h (by omega : 1 < c) hpeak hmax
    hg P R hstart hP hlow hR hout hhigh
  have hsmall : c ≤ X.card := by
    obtain ⟨v,hv⟩ := hpeak
    exact hv ▸ hits_le X Y v
  have h₁ := Nat.mul_le_mul_left k (weight_difference (show 1+s ≤ c by omega)
    (show j*s ≤ c by omega) hsmall hst)
  rw [← Nat.mul_assoc] at h₁
  have hpos := hb.card_pos
  by_contra! hbad
  have := Nat.mul_le_mul_right X.card hbad
  omega

omit [NeZero p] in
private theorem peak_contradiction {x y n c : ℕ}
    (hx : 4096 ≤ x) (hy : x ≤ y) (hn : n ≤ x)
    (he : x+y+n=p+4) (hup : 2*c ≤ x+68)
    (h : x*y + (n+2*160)*c ≤ p*c + n+2*160+11*160*(160+1)) : False := by
  have h₁ := Nat.mul_le_mul_right (p-n-2*160) hup
  have hsub := Nat.sub_add_cancel (show 2*160 ≤ p-n by omega)
  have hsub' := Nat.sub_add_cancel (show n ≤ p by omega)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hy
  have hk : 68*v ≤ x*v := Nat.mul_le_mul_right v (by omega)
  have hrel : p-n-2*160 + 324 = x+y := by omega
  have hre : p-n-2*160 + (2*160+n) = p := by rw [← add_assoc,hsub,hsub']
  nlinarith [congrArg (fun k => k*x) hrel,congrArg (fun k => k*c) hre,
    congrArg (fun k => k*x) hv]

theorem no_small_shift (hp : p.Prime) (hodd : 2 < p) (hb : B.Nonempty)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card + Y.card + B.card = p+4) (h : Avoids X B Y)
    (hpeak : ∃ z, hits X Y z = c) (hmax : ∀ z, hits X Y z ≤ c)
    (hbig : 4096 ≤ X.card) (hhalf : X.card + 2 ≤ 2*c)
    (hn : 4 ≤ B.card) (hg : Expansion B 3 2) (hd : d ≠ 0)
    (hlo : 2 ≤ loss B B d) (hhi : loss B B d ≤ 5) : False := by
  have hlin := linear_side hp hn hx hy he h
  have hs : loss X X d ≤ 11 := by
    have := shift_control hp hx (by omega) (by omega) h d (by omega)
    omega
  have slow := slow_bound hp hodd hb hx hy he h hpeak hmax hd hlo hs hg
    (j := 2) (by decide) (by omega) (by decide) (by omega)
  have hh := peak_mass hp hodd hd hs hb h (k := 160) (by omega) hmax (by omega)
  exact peak_contradiction hbig hy hx he (by omega) hh

end Ouyang
