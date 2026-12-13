module

public import Ouyang.Coordinates
public import Ouyang.Correlation

/-! Aynı kümenin iki ayrı yönde ikişer parçaya bölünebilmesi. -/
public section

namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {u d v : ZMod p} {B : Finset (ZMod p)} {l g s w k : ℕ}

/-- İki boşluktan da kısa bir kaydırma, her parçanın sonundan eleman kaybeder. -/
theorem TwoBlocks.short_loss (hp : p.Prime) (hd : d ≠ 0)
    (h : TwoBlocks B u d l g s w) (hg : k ≤ g) (hw : k ≤ w) :
    min k l + min k s ≤ loss B B (k * d) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have ⟨hl,_,hs,_,he,_,hm⟩ := h
  let J := Ico (l-k) l ∪ Ico (l+g+(s-k)) (l+g+s)
  have hc : J.card = min k l + min k s := by
    have hdis : Disjoint (Ico (l-k) l) (Ico (l+g+(s-k)) (l+g+s)) := by
      rw [disjoint_left]
      intro i hi hi'
      have := mem_Ico.mp hi
      have := mem_Ico.mp hi'
      omega
    unfold J
    rw [card_union_of_disjoint hdis, Nat.card_Ico, Nat.card_Ico]
    omega
  rw [loss_filter, ← hc]
  apply card_le_card_of_injOn (term u d)
  · intro i hi
    simp only [J, mem_coe, mem_union, mem_Ico] at hi
    rw [mem_coe, mem_filter, ← term_add, hm _ (by omega), hm _ (by omega)]
    omega
  · intro i hi j hj
    simp only [J, mem_coe, mem_union, mem_Ico] at hi hj
    exact term_inj hp hd (by omega) (by omega)

/-- Birinci parçanın k kadar ötelenmesi en fazla l−k noktada ilk parçaya,
en fazla s noktada ikinci parçaya düşebilir. -/
theorem TwoBlocks.first_loss (hp : p.Prime) (hd : d ≠ 0)
    (h : TwoBlocks B u d l g s w) (hk : k ≤ w) :
    min k l ≤ loss B B (k * d) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have ⟨hl,_,hs,_,he,hn,hm⟩ := h
  have hlow : hits B B (k*d) ≤ (l-k)+s := by
    rw [hits_inter, inter_comm]
    let J := Ico (min k l) l ∪ Ico (l+g) (l+g+s)
    have hsub : (B ∩ shifted B (k*d)) ⊆ J.image (term u d) := by
      intro b hb
      obtain ⟨hB,hb⟩ := mem_inter.mp hb
      obtain ⟨i,hi,rfl⟩ := term_index hp hd u b
      have hmem := (hm i hi).mp hB
      refine mem_image.mpr ⟨i, ?_, rfl⟩
      simp only [J, mem_union, mem_Ico]
      by_cases hle : k ≤ i
      · omega
      obtain ⟨b,hb,he'⟩ := mem_image.mp hb
      obtain ⟨j,hj,rfl⟩ := term_index hp hd u b
      rw [← term_add] at he'
      by_cases h : j+k < p
      · have := term_inj hp hd h hi he'
        omega
      rw [show j+k = j+k-p+p by omega, term_cycle] at he'
      have heq := term_inj hp hd (show j+k-p < p by omega) hi he'
      have := (hm j hj).mp hb
      omega
    have hcard : J.card ≤ (l-k)+s := by
      have hle := card_union_le (Ico (min k l) l) (Ico (l+g) (l+g+s))
      rw [Nat.card_Ico, Nat.card_Ico] at hle
      unfold J
      omega
    exact (card_le_card hsub).trans (card_image_le.trans hcard)
  have hbound := hits_loss B B (k*d)
  omega

theorem TwoBlocks.last_loss (hp : p.Prime) (hd : d ≠ 0)
    (h : TwoBlocks B u d l g s w) (hk : k ≤ w) :
    min k s ≤ loss B B (k * d) := by
  have ⟨hl,_,hs,_,he,hn,hm⟩ := h
  have hcard : (Ico (l+g+(s-k)) (l+g+s)).card = min k s := by
    rw [Nat.card_Ico]
    omega
  rw [← hcard, loss_filter]
  apply card_le_card_of_injOn (term u d)
  · intro i hi
    have := mem_Ico.mp hi
    rw [mem_coe, mem_filter, ← term_add, hm _ (by omega), hm _ (by omega)]
    omega
  · intro i hi j hj
    have := mem_Ico.mp hi
    have := mem_Ico.mp hj
    exact term_inj hp hd (by omega) (by omega)

/-- İlk parçayı kendisiyle kesiştirmeyen bir kaydırma için en fazla s
tane nokta ikinci parçaya taşınabilir. -/
theorem TwoBlocks.far_loss (hp : p.Prime) (hd : d ≠ 0)
    (h : TwoBlocks B u d l g s w) (hlo : l ≤ k) (hhi : l + k ≤ p) :
    l ≤ loss B B (k*d) + s := by
  have ⟨hl,_,hs,_,he,hn,hm⟩ := h
  let J := (range l).filter fun i => term u d i + k * d ∈ B
  have hj : J.card ≤ s := by
    have hj' : J.card ≤ (Ico (l+g) (l+g+s)).card := by
      apply card_le_card_of_injOn (fun i => i+k)
      · intro i hi
        obtain ⟨hi,hb⟩ := mem_filter.mp hi
        have := mem_range.mp hi
        rw [← term_add, hm _ (by omega)] at hb
        exact mem_Ico.mpr (by dsimp only; omega)
      · exact fun _ _ _ _ ht => Nat.add_right_cancel ht
    rw [Nat.card_Ico] at hj'
    omega
  have hrest : ((range l).filter fun i => term u d i + k*d ∉ B).card ≤ loss B B (k*d) := by
    rw [loss_filter]
    apply card_le_card_of_injOn (term u d)
    · intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      have := mem_range.mp hi
      exact mem_filter.mpr ⟨(hm _ (by omega)).mpr (by omega),hb⟩
    · intro i hi j hj
      have := mem_range.mp (mem_filter.mp hi).1
      have := mem_range.mp (mem_filter.mp hj).1
      exact term_inj hp hd (by omega) (by omega)
  have hsum := card_filter_add_card_filter_not (s := range l)
    (fun i => term u d i + k*d ∈ B)
  rw [card_range] at hsum
  unfold J at hj
  omega

variable {A T : Finset (ZMod p)}

theorem spaced_blocks (hp : p.Prime) (ho : Obstruction A B T) (hd : d ≠ 0)
    (hl : loss B B d ≤ 2) : ∃ u l g s w, TwoBlocks B u d l g s w ∧ 2 ≤ g ∧ g ≤ w := by
  have hnot : ¬ OneRun B d := fun h => no_run_obstruction hp ho (.inr h)
  have hl' : 2 ≤ loss B B d := by
    by_contra! h
    exact hnot ⟨hd, by omega⟩
  obtain ⟨u,l,g,s,w,h,hgw⟩ := blocks_of_two hp hd (le_antisymm hl hl')
  have hg := h.gap
  refine ⟨_,_,_,_,_,h,?_,hgw⟩
  by_contra! ht
  have : g = 1 := by omega
  subst g
  exact no_single_hole_obstruction hp ho (h.one_gap hp hd)

theorem double_lower (hp : p.Prime) (ho : Obstruction A B T) (hn : 8 ≤ B.card)
    (hd : d ≠ 0) (hl : loss B B d ≤ 2) : 3 ≤ loss B B (d+d) := by
  obtain ⟨u,l,g,s,w,h,hg,hgw⟩ := spaced_blocks hp ho hd hl
  have h₂ := h.short_loss hp hd hg (by omega)
  rw [Nat.cast_ofNat, two_mul] at h₂
  have := h.left
  have := h.right
  have := h.size
  omega

theorem double_upper (B : Finset (ZMod p)) (d : ZMod p) :
    loss B B (d+d) ≤ 2 * loss B B d := by
  have h := triangle_diff (shifted B (d+d)) (shifted B d) B
  rw [← loss_between, add_sub_cancel_right] at h
  unfold loss at *
  omega

/-- Yön, işareti seçilerek 1 ile p/2 arasına alınır. -/
private theorem small_index (hp : p.Prime) (hbig : 2 < p) (hd : d ≠ 0) (hv : v ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ 2*k < p ∧ ((k : ZMod p)*d = v ∨ (k : ZMod p)*d = -v) := by
  obtain ⟨k,hk,he⟩ := term_index hp hd 0 v
  rw [term, zero_add] at he
  have hk' : k ≠ 0 := by rintro rfl; simp [hv.symm] at he
  by_cases h : 2*k < p
  · exact ⟨k, by omega, h, .inl he⟩
  have hodd := hp.eq_two_or_odd
  refine ⟨p-k,by omega,by omega,.inr ?_⟩
  rw [Nat.cast_sub hk.le, ZMod.natCast_self, zero_sub, neg_mul, he]

/-- Bir engelde en çok iki parça veren sıfırdan farklı bütün yönler
aynı işaretsiz farktır. -/
theorem unique_two_direction (hp : p.Prime) (ho : Obstruction A B T) (hn : 8 ≤ B.card)
    (hd : d ≠ 0) (hv : v ≠ 0) (hd' : loss B B d ≤ 2) (hv' : loss B B v ≤ 2) :
    v = d ∨ v = -d := by
  have hn' : 3 * B.card ≤ p := by
    have hs := ho.2.2.1
    have hc := ho.2.2.2.1
    omega
  obtain ⟨u,l,g,s,w,h,hg,hgw⟩ := spaced_blocks hp ho hd hd'
  have hl := h.left
  have hs := h.right
  have he := h.length
  have hc := h.size
  obtain ⟨k,hk,hp',hkv⟩ := small_index hp (by omega : 2 < p) hd hv
  have hk' : loss B B (k*d) ≤ 2 := by
    rcases hkv with h|h
    · rwa [h]
    · rwa [h, loss_self_neg]
  have hkne : (k : ZMod p)*d ≠ 0 := hkv.elim
    (fun e => e.symm ▸ hv) (fun e => e.symm ▸ neg_ne_zero.mpr hv)
  by_cases hkw : k ≤ w
  · have h₁ := h.first_loss hp hd hkw
    have h₂ := h.last_loss hp hd hkw
    have hk₂ : k ≤ 2 := by omega
    have h₃ := h.short_loss hp hd (hk₂.trans hg) hkw
    have hke : k = 1 := by omega
    rw [hke, Nat.cast_one, one_mul] at hkv
    exact hkv.imp Eq.symm (fun e => by rw [e, neg_neg])
  · have h₁ := h.far_loss hp hd (k := k) (by omega) (by omega)
    have h₂ := h.rotate.far_loss hp hd (k := k) (by omega) (by omega)
    let r := p-2*k
    have hr : 0 < r := by unfold r; omega
    have hr' : r ≤ g := by unfold r; omega
    have hdoub : (r : ZMod p)*d = -(k*d + k*d) := by
      unfold r
      rw [Nat.cast_sub hp'.le, ZMod.natCast_self, zero_sub, Nat.cast_mul,
        Nat.cast_ofNat, two_mul, neg_mul, add_mul]
    have h₃ := h.short_loss hp hd hr' (hr'.trans hgw)
    rw [hdoub, loss_self_neg] at h₃
    have h₄ := double_upper B (k*d)
    have hsmall : r ≤ 2 := by omega
    have hodd := hp.eq_two_or_odd
    have hr₁ : r = 1 := by unfold r at *; omega
    have h₅ := double_lower hp ho hn hkne hk'
    rw [← loss_self_neg, ← hdoub, hr₁, Nat.cast_one, one_mul] at h₅
    omega

end Ouyang
