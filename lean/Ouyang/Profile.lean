module

public import Ouyang.Spectrum

/-!
Transfer between the two highest levels of the intersection distribution and the loss
distributions.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p k q s b c i j : ℕ} [NeZero p] {X Y B S : Finset (ZMod p)}

structure Profile (X B Y : Finset (ZMod p)) (s b c q k : ℕ) : Prop where
  prime : p.Prime
  many : 9 ≤ B.card
  small : B.card ≤ X.card
  order : X.card ≤ Y.card
  total : X.card+Y.card+B.card=p+4
  avoid : Avoids X B Y
  depth : q ≤ 3
  room : B.card+2+k+q ≤ p
  gain : Expansion B q k
  seek : ∃ d : ZMod p, d ≠ 0 ∧ (loss X X d ≤ s ∨ loss Y Y d ≤ s)
  bound : ∀ d : ZMod p, d ≠ 0 → s ≤ loss X X d ∧ s ≤ loss Y Y d
  peak : ∃ z, hits X Y z = c
  cap : ∀ z, hits X Y z ≤ c
  top : q+1 ≤ (atLeast X Y b).card
  next : (atLeast X Y (b+1)).card ≤ q

theorem find_top (X Y : Finset (ZMod p)) (hq : q < p) :
    ∃ b, q+1 ≤ (atLeast X Y b).card ∧ (atLeast X Y (b+1)).card ≤ q := by
  let V := (range (X.card+1)).filter fun t => q+1 ≤ (atLeast X Y t).card
  have h₀ : 0 ∈ V := by simp [V,atLeast,ZMod.card]; omega
  obtain ⟨b,hb,hmax⟩ := exists_max_image V id ⟨_,h₀⟩
  refine ⟨b,(mem_filter.mp hb).2,?_⟩
  by_contra! hbad
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (atLeast X Y (b+1)).card by omega)
  have := (mem_atLeast.mp hz).trans (hits_le X Y z)
  have h := hmax (b+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),hbad⟩)
  exact Nat.not_succ_le_self b h

theorem cross_partition (X Y : Finset (ZMod p)) (i : ℕ) :
    crossSize X Y i + (atLeast X Y (i+1)).card = p := by
  have h : (below (hits X Y) i)ᶜ = atLeast X Y (i+1) := by
    ext u;simp only [mem_compl,mem_below,mem_atLeast];omega
  rw [crossSize,← h,card_add_card_compl,ZMod.card]

theorem cross_mono (X Y : Finset (ZMod p)) (h : i ≤ j) :
    crossSize X Y i ≤ crossSize X Y j :=
  card_le_card fun _ hu => mem_below.mpr ((mem_below.mp hu).trans h)

theorem Profile.basic (h : Profile X B Y s b c q k) :
    1 < b ∧ b ≤ c ∧ c ≤ X.card := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (atLeast X Y b).card by have := h.top;omega)
  obtain ⟨v,hv⟩ := h.peak
  refine ⟨?_,(mem_atLeast.mp hu).trans (h.cap u),hv ▸ hits_le X Y v⟩
  by_contra! hlt
  have hq := h.room
  have ht := h.next
  have hi := h.total
  have hn := h.many
  have hx := h.small
  have hy := h.order
  have h₁ : X.card*Y.card ≤ B.card+q*X.card+p := by
    have hle (z : ZMod p) : hits X Y z ≤ 1 + if z ∈ atLeast X Y (b+1) then X.card else 0 := by
      split
      · have := hits_le X Y z;omega
      · rename_i hno;rw [mem_atLeast] at hno;omega
    have hs := sum_le_sum (s := univ) (fun z _ => hle z)
    rw [hits_sum,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one,
      ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at hs
    have := Nat.mul_le_mul_right X.card ht
    omega
  have hq3 : q ≤ 3 := by
    exact h.depth
  nlinarith [Nat.mul_le_mul_right X.card hq3,
    Nat.mul_le_mul (show 9 ≤ X.card by omega) (show 9 ≤ Y.card by omega),
    Nat.mul_le_mul_right (Y.card-9) (show 9 ≤ X.card by omega),
    congrArg (fun a => X.card*a) (show Y.card-9+9=Y.card by omega)]

theorem Profile.rare (h : Profile X B Y s b c q k) (hi : i < b) :
    crossSize X Y i + q < p := by
  have hs : atLeast X Y b ⊆ atLeast X Y (i+1) :=
    fun _ hu => mem_atLeast.mpr (le_trans hi (mem_atLeast.mp hu))
  have := h.top.trans (card_le_card hs)
  have := cross_partition X Y i
  omega

theorem Profile.finite_peak (h : Profile X B Y s b c q k) (hi : i < c) :
    crossSize X Y i < p := by
  obtain ⟨z,hz⟩ := h.peak
  have : (atLeast X Y (i+1)).Nonempty := ⟨z,mem_atLeast.mpr (by omega)⟩
  have := this.card_pos
  have := cross_partition X Y i
  omega

theorem Profile.first (h : Profile X B Y s b c q k) :
    B.card ≤ crossSize X Y 1 :=
  card_le_card fun u hu => mem_below.mpr (h.avoid u hu)

theorem Profile.union_bound (h : Profile X B Y s b c q k) (hsi : s ≤ i) :
    min (p-q) (B.card+(layer X X i ∪ layer Y Y i).card+k-1) ≤ crossSize X Y (i+1) ∧
    3 ≤ (layer X X i ∪ layer Y Y i).card := by
  let Q := layer X X i ∪ layer Y Y i
  have hsub : B+Q ⊆ below (hits X Y) (i+1) := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    have hh : hits X Y u ≤ 1 := h.avoid _ hu
    have hm := hits_shift X Y u v
    rw [mem_below]
    simp only [Q,mem_union,mem_layer] at hv
    omega
  obtain ⟨d,hd,h₀⟩ := h.seek
  have h₁ : ({0,d,-d} : Finset (ZMod p)) ⊆ Q := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    change v ∈ layer X X i ∪ layer Y Y i
    rw [mem_union,mem_layer,mem_layer]
    rcases hv with rfl|rfl|rfl
    · rw [loss_zero];omega
    · omega
    · rw [loss_self_neg,loss_self_neg];omega
  have hq : 3 ≤ Q.card := (three_steps h.prime (by have := h.many;have := h.room;omega) hd).symm.le.trans
    (card_le_card h₁)
  exact ⟨(h.gain Q hq).trans (card_le_card hsub),hq⟩

theorem Profile.low (h : Profile X B Y s b c q k) :
    B.card+k+2 ≤ crossSize X Y (s+1) := by
  have := h.room
  have := h.union_bound (le_refl s)
  omega

theorem Profile.transfer (h : Profile X B Y s b c q k) (hs : S = X ∨ S = Y)
    (hi : i+1 < c) :
    B.card+selfSize S i + (if s ≤ i ∧ i+1 < b then k else 0) ≤ crossSize X Y (i+1) := by
  have he := selfSize_eq S i
  split
  · rename_i hm
    have hl := h.rare hm.2
    have hn := h.union_bound hm.1
    have hu : layer S S i ⊆ layer X X i ∪ layer Y Y i := by
      rcases hs with rfl|rfl
      · exact subset_union_left
      · exact subset_union_right
    have := card_le_card hu
    omega
  have hsub : B+layer S S i ⊆ below (hits X Y) (i+1) := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    have hh : hits X Y u ≤ 1 := h.avoid _ hu
    have hm := hits_shift X Y u v
    rw [mem_below]
    rw [mem_layer] at hv
    rcases hs with rfl|rfl <;> omega
  have hb : B.Nonempty := card_pos.mp (by have := h.many;omega)
  have hl : (layer S S i).Nonempty := ⟨0,mem_layer.mpr (by rw [loss_zero];omega)⟩
  have hc := (ZMod.cauchy_davenport h.prime hb hl).trans (card_le_card hsub)
  change min p _ ≤ crossSize X Y (i+1) at hc
  have := h.finite_peak hi
  omega

end Ouyang
