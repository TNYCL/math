module

public import Ouyang.Approximation

/-! Büyük bir asalda en küçük toplam ortağını iki terime düşürmek. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p L t : ℕ} {B Q : Finset (ZMod p)} {u d : ZMod p}

theorem cut_by_count (hp : p.Prime) (hd : d ≠ 0) (hb : B.Nonempty)
    (hq : ∀ b ∈ Q, ∃ i ≤ L, term u d i = b) (h : B.card*L < p) :
    Rectifiable B Q := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have ht := Nat.mul_le_mul_right L hb.card_pos
  rw [Nat.one_mul] at ht
  apply rectifiable_of_cut hp hd (ht.trans_lt h) hq
  by_contra! hfull
  have hsub : univ ⊆ B + (range L).image (term u d) := by
    intro z _
    obtain ⟨a,ha,i,hi,he⟩ := hfull z
    exact mem_add.mpr ⟨a,ha,_,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,he⟩
  have hc := (card_le_card hsub).trans card_add_le
  have hle := hc.trans (Nat.mul_le_mul_left B.card card_image_le)
  rw [card_univ,ZMod.card,card_range] at hle
  omega

theorem short_rectifiable (hp : p.Prime) (hb : B.Nonempty) (hq : Q.Nonempty)
    (h : (2*B.card)^(Q.card-1)<p) : Rectifiable B Q := by
  let : Fact p.Prime := ⟨hp⟩
  have hn := hb.card_pos
  obtain ⟨u,e,_,he,_,_,_,hs⟩ := short_progression hp (by omega : 2 ≤ 2*B.card)
    hq le_rfl h (one_ne_zero : (1 : ZMod p) ≠ 0)
  apply cut_by_count hp he hb hs
  rw [← Nat.mul_assoc, Nat.mul_comm B.card 2]
  have := Nat.mul_div_le (p-1) (2*B.card)
  omega

/-- Bir ağırlık sıralaması varsa tek biçimde gösterilen en küçük toplam,
ortağın bir elemanı silindiğinde kaybolur. -/
theorem sum_shrinks (hr : Rectifiable B Q) (hb : B.Nonempty) (hq : Q.Nonempty) :
    ∃ v ∈ Q, (B+Q.erase v).card < (B+Q).card := by
  obtain ⟨w,g,h,_,hi,he⟩ := hr
  obtain ⟨a,ha,hmin⟩ := exists_min_image B g hb
  obtain ⟨v,hv,hmin'⟩ := exists_min_image Q h hq
  refine ⟨v,hv,card_lt_card ⟨Finset.add_subset_add_left (erase_subset v Q),?_⟩⟩
  intro hsub
  obtain ⟨b,hb',u,hu,heq⟩ := mem_add.mp (hsub (mem_add.mpr ⟨a,ha,v,hv,rfl⟩))
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  have h₁ := he b hb' u hu
  rw [heq,he a ha v hv] at h₁
  have := hmin b hb'
  have := hmin' u hu
  exact hne (hi (by omega))

theorem tight_direction (hp : p.Prime) (hb : B.Nonempty) (h : Partner B Q t)
    (hsize : (2*B.card)^(t+2)<p) :
    ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ t+2 := by
  classical
  have hex : ∃ n, ∃ V, Partner B V t ∧ V.card = n := ⟨_,Q,h,rfl⟩
  obtain ⟨V,hv,he⟩ := Nat.find_spec hex
  have hmin (U) (hu : Partner B U t) : V.card ≤ U.card := he ▸ Nat.find_min' hex ⟨U,hu,rfl⟩
  have hsmall := partner_size hp hb hv hmin
  have ⟨h₂,hg,hcap⟩ := hv
  have ht : V.card ≤ 2 := by
    by_contra! hlt
    have hne : V.Nonempty := card_pos.mp (by omega)
    have hpow := Nat.pow_le_pow_right (show 0 < 2*B.card by have := hb.card_pos; omega)
      (show V.card-1 ≤ t+2 by omega)
    have hr := short_rectifiable hp hb hne (hpow.trans_lt hsize)
    obtain ⟨v,hm,hl⟩ := sum_shrinks hr hb hne
    have := card_erase_of_mem hm
    have := hmin (V.erase v) ⟨by omega,by omega,by omega⟩
    omega
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp h₂
  have hsub : ({u,v} : Finset (ZMod p)) ⊆ V := by simp [insert_subset_iff,hu,hv]
  have hle := card_le_card (Finset.add_subset_add_left (s := B) hsub)
  rw [card_pair_growth] at hle
  exact ⟨u-v,sub_ne_zero.mpr hne,by omega⟩

theorem tight_expansion (hp : p.Prime) (hb : B.Nonempty)
    (hsize : (2*B.card)^(t+2)<p)
    (hno : ∀ d : ZMod p, d ≠ 0 → t+3 ≤ loss B B d) :
    Expansion B 1 (t+2) := by
  intro Q hQ
  by_contra! he
  obtain ⟨d,hd,hl⟩ := tight_direction hp hb
    (show Partner B Q t from ⟨by omega,by omega,by omega⟩) hsize
  have := hno d hd
  omega

end Ouyang
