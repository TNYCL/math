module

public import Ouyang.Dense

/-!
Apply the second moment on the complement to shifts from both individual rows and pairs of
rows.
-/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p q k h s : ℕ} {X B Y : Finset (ZMod p)} {d : ZMod p}

theorem Expansion.neg (hg : Expansion B q k) : Expansion (-B) q k := by
  intro V hv
  have := hg (-V) (by rw [card_neg];omega)
  rw [card_neg] at this ⊢
  rw [← card_neg (-B + V), neg_add, neg_neg]
  exact this

theorem Expansion.basic (hp : p.Prime) (hb : B.Nonempty) : Expansion B 0 0 := by
  intro V hv
  simpa using ZMod.cauchy_davenport hp hb (show V.Nonempty from card_pos.mp (by omega))

theorem dense_complement [NeZero p] (hl : ∀ b ∈ B, hits X Y b ≤ h) :
    ∀ v ∈ -B, X.card ≤ hits Yᶜ X v + h := by
  rintro v hv
  obtain ⟨b,hb,rfl⟩ := mem_neg.mp hv
  rw [hits_reverse,show hits X Yᶜ b = loss X Y b by simp only [hits,loss_filter,mem_compl]]
  have := hl b hb
  have := hits_loss X Y b
  omega

private theorem dense_numeric {n x D a : ℕ} (hn : 9 ≤ n) (hx : n ≤ x)
    (hd : D+4=x+n) (hs : 1+s ≤ x) (ha : a=x-(1+s))
    (hm : D*1 + k*denseWeight (n-3) a + n*((x-1)*D) ≤
      D*x + D*D*1 + (n-3)*(D*x)) :
    k*((x-(1+s))*(D-s)) + D*(x+5) ≤ D*(2*n) := by
  rw [denseWeight,show a+(n-3)=D-s by omega,ha] at hm
  nlinarith only [hm,congrArg (fun t => D*t) hd,
    congrArg (fun t => t*(D*x)) (Nat.sub_add_cancel (show 3 ≤ n by omega)),
    congrArg (fun t => n*(t*D)) (Nat.sub_add_cancel (show 1 ≤ x by omega))]

theorem dense_direction [NeZero p] (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hg : Expansion B q k) (hd : k ≤ loss B B d) (hs : loss X X d ≤ s)
    (hs' : 1+s ≤ X.card)
    (hroom : X.card * X.card < X.card + (p+1-B.card-k-q)*2) :
    k*((X.card-(1+s))*(Yᶜ.card-s))+Yᶜ.card*(X.card+5) ≤ Yᶜ.card*(2*B.card) := by
  have hD : Yᶜ.card+4=X.card+B.card := by rw [card_compl,ZMod.card];omega
  have ht := card_le_univ Y
  rw [ZMod.card] at ht
  have hm := dense_complement (h := 1) h
  let P := shifted (-B) d \ (-B)
  have h₁ : k ≤ P.card := by change k ≤ loss (-B) (-B) d;rw [loss_neg_both];exact hd
  have h₂ : P ⊆ (-B)ᶜ := fun _ hu => mem_compl.mpr (mem_sdiff.mp hu).2
  have h₃ (u) (hu : u ∈ P) : X.card-(1+s) ≤ hits Yᶜ X u := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_sdiff.mp hu).1
    have := hm v hv
    have hh := (hits_shift Yᶜ X (v+d) (-d)).2
    rw [add_assoc,add_neg_cancel,add_zero,loss_self_neg] at hh
    omega
  have hu := dense_bound (l := B.card-3) hp (by omega) (by omega) hm hg.neg
    (by rw [card_neg];exact hroom) P h₁ h₂ h₃
  rw [card_neg] at hu
  exact dense_numeric hn hx hD hs' rfl hu

private theorem double_numeric {x n D r : ℕ} (hx : 9 ≤ x) (hn : 9 ≤ n)
    (hd : D+4=x+n) (hr : r < n) (hs : s ≤ n-2)
    (hm : D*2 + (n-r)*((x+s-2)*D) ≤ D*(x+s)+D*D*2+(n-s-2)*(D*(x+s))) :
    (4+s)*(x+s+2)+2+4*r ≤ r*(x+s+2)+5*(x+s)+4*n := by
  have hh : 2 + (n-r)*(x+s-2) ≤ x+s+D*2+(n-s-2)*(x+s) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
    nlinarith only [hm]
  nlinarith only [hh,hd,congrArg (fun t => t*(x+s)) (show n-s-2+s+2=n by omega),
    congrArg (fun t => t*(n-r)) (show x+s-2+2=x+s by omega),
    congrArg (fun t => t*(x+s)) (show n-r+r=n by omega),show n-r+r=n by omega]

theorem dense_double (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hd : loss B B d < B.card)
    (hroom : (X.card+loss X X d)*(X.card+loss X X d) <
      X.card+loss X X d+(p+1-(B.card-loss B B d))*3) :
    (4+loss X X d)*(X.card+loss X X d+2)+2+4*loss B B d ≤
      loss B B d*(X.card+loss X X d+2)+5*(X.card+loss X X d)+4*B.card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let C := B.filter fun b => b+d ∈ B
  let U := shifted X d ∪ X
  have hc : C.card+loss B B d=B.card := hits_loss B B d
  have hu : X.card+loss X X d=U.card := by rw [Nat.add_comm]; exact card_sdiff_add_card _ _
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
  have hm := dense_complement hpairs
  have hD : Yᶜ.card+4=X.card+B.card := by rw [card_compl,ZMod.card];omega
  have hne : (-C).Nonempty := card_pos.mp (by rw [card_neg];omega)
  obtain ⟨u,hu'⟩ := id hne
  have := hm u hu'
  have := hits_le Yᶜ U u
  have hle := dense_bound (l := B.card-loss X X d-2) (a := 0) hp (by omega) (by omega) hm
    (.basic hp hne) (by rw [card_neg,← hu,show C.card=B.card-loss B B d by omega];exact hroom)
    ∅ (by simp) (by simp) (by simp)
  rw [card_neg,← hu,show C.card=B.card-loss B B d by omega,zero_mul,add_zero] at hle
  exact double_numeric (by omega) hn hD hd (by omega) hle

end Ouyang
