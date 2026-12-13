module

public import Ouyang.Progression

/-! İki satırın D'de birlikte kaçırdığı noktaları da hesaba katıyoruz. -/

public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B D : Finset (ZMod p)}

/-- İki farklı satır bulamazsak D'deki eksik parçaların ikişer ikişer
ayrık olması gerekir. Bu da toplam boyutları için bir üst sınır verir. -/
theorem overlap_pair {r : ℕ} (hb : 2 ≤ B.card)
    (hsize : D.card + 1 = A.card + r) (hshort : D.card < B.card * r)
    (hsub : ∀ u ∈ B, loss A D u ≤ 1) :
    ∃ v ∈ B, ∃ w ∈ B, v ≠ w ∧ (shifted A v \ shifted A w).card ≤ r := by
  by_contra! h
  let gaps := fun v => D \ shifted A v
  have hle (v) (hv : v ∈ B) : (gaps v).card ≤ r := by
    have hh := hsub v hv
    unfold loss at hh
    have he := card_sdiff_add_card_inter D (shifted A v)
    have he' := card_sdiff_add_card_inter (shifted A v) D
    rw [inter_comm, shifted_card] at he'
    unfold gaps
    omega
  have ht (v) (hv : v ∈ B) : (gaps v).card = r := by
    have hn : (B.erase v).Nonempty := by rw [← card_pos, card_erase_of_mem hv]; omega
    obtain ⟨w, hw⟩ := hn
    obtain ⟨hnv, hw⟩ := mem_erase.mp hw
    have hh := h w hw v hv hnv
    have h₁ := hsub w hw
    unfold loss at h₁
    have h₂ := triangle_diff (shifted A w) D (shifted A v)
    have h₃ := hle v hv
    unfold gaps at *
    omega
  have hdis : (B : Set (ZMod p)).PairwiseDisjoint gaps := by
    intro v hv w hw hne
    apply disjoint_left.mpr
    intro z hvz hwz
    have hz := (mem_sdiff.mp hvz).2
    have hinc : shifted A v \ shifted A w ⊆
        (shifted A v \ D) ∪ (gaps w).erase z := by
      intro y hy
      obtain ⟨hyv, hyw⟩ := mem_sdiff.mp hy
      by_cases hyD : y ∈ D
      · exact mem_union_right _ (mem_erase.mpr
          ⟨by rintro rfl; exact hz hyv, mem_sdiff.mpr ⟨hyD, hyw⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hyv, hyD⟩)
    have hcount := (card_le_card hinc).trans (card_union_le _ _)
    rw [card_erase_of_mem hwz] at hcount
    have hh := h v hv w hw hne
    have hr := ht w hw
    have h₁ := hsub v hv
    unfold loss at h₁
    have hp₀ := card_pos.mpr (show (gaps w).Nonempty from ⟨z, hwz⟩)
    omega
  have hinc : B.biUnion gaps ⊆ D := by
    intro z hz
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hz
    exact (mem_sdiff.mp hv).1
  have hcount := card_le_card hinc
  rw [card_biUnion hdis, sum_const_nat ht] at hcount
  exact hshort.not_ge hcount

theorem union_shift_card (B : Finset (ZMod p)) (d : ZMod p) :
    (B ∪ shifted B d).card = B.card + loss B B d := by
  have h := card_sdiff_add_card_inter (shifted B d) B
  have h' := card_union_add_card_inter B (shifted B d)
  rw [inter_comm] at h
  unfold loss
  omega

variable [NeZero p]

/-- Tek aritmetik dizi olmayan satır kümelerinde bir iyi fark,
tek bir katmana en az üç yeni kaydırma ekler. -/
theorem improved_layer (hp : p.Prime) (hb : 2 ≤ B.card)
    (hn : ∀ d : ZMod p, d ≠ 0 → 2 ≤ loss B B d)
    {r : ℕ} (hsize : D.card + 1 = A.card + r)
    (hshort : D.card < B.card * r) (hsub : B ⊆ layer A D 1) :
    min p (B.card + 3) ≤ (layer A D (1 + r)).card := by
  obtain ⟨v, _, w, _, hvw, hpair⟩ :=
    overlap_pair hb hsize hshort (fun u hu => mem_layer.mp (hsub hu))
  let d := v + -w
  have hd : d ≠ 0 := by rw [show d = v - w by unfold d; abel]; exact sub_ne_zero.mpr hvw
  have hrev : (shifted A w \ shifted A v).card ≤ r := by
    have h₁ := card_sdiff_add_card_inter (shifted A v) (shifted A w)
    have h₂ := card_sdiff_add_card_inter (shifted A w) (shifted A v)
    rw [inter_comm, shifted_card] at h₁
    rw [shifted_card] at h₂
    omega
  have hstep (u) (hu : u ∈ B) (i j : ZMod p)
      (ht : (shifted A i \ shifted A j).card ≤ r) :
      u + i + -j ∈ layer A D (1 + r) := by
    have h₁ := mem_layer.mp (hsub hu)
    rw [mem_layer, loss]
    unfold loss at h₁
    have h₂ := triangle_diff (shifted A (u + i + -j)) (shifted A u) D
    rw [shift_pair] at h₂
    omega
  let C := B ∪ shifted B d
  have hc : B.card + 2 ≤ C.card := by
    unfold C
    rw [union_shift_card]
    exact Nat.add_le_add_left (hn d hd) _
  have hc' : C.Nonempty := card_pos.mp (by omega)
  have htwo : ({0, -d} : Finset (ZMod p)).card = 2 := by
    rw [card_insert_of_notMem, card_singleton]
    rw [mem_singleton]
    exact Ne.symm (neg_ne_zero.mpr hd)
  have hinc : C + ({0, -d} : Finset (ZMod p)) ⊆ layer A D (1 + r) := by
    intro z hz
    obtain ⟨u, hu, t, ht, rfl⟩ := mem_add.mp hz
    have hbase : B ⊆ layer A D (1 + r) := hsub.trans (layer_mono _ _ (by omega))
    simp only [mem_insert, mem_singleton] at ht
    rcases mem_union.mp hu with hu | hu
    · rcases ht with rfl | rfl
      · simpa using hbase hu
      · rw [show u + -d = u + w + -v by unfold d; abel]
        exact hstep u hu w v hrev
    · obtain ⟨b, hb', rfl⟩ := mem_image.mp hu
      rcases ht with rfl | rfl
      · rw [show b + d + 0 = b + v + -w by unfold d; abel]
        exact hstep b hb' v w hpair
      · simpa using hbase hb'
  have hcd := (ZMod.cauchy_davenport hp hc'
    (show ({0, -d} : Finset (ZMod p)).Nonempty from ⟨0, by simp⟩)).trans (card_le_card hinc)
  omega

end Ouyang
