module

public import Ouyang.LongBlock

/-!
Tam sayılarda iki uçtan boşluk seçimi. Uzun bir dolu aralığın iki yanındaki
eksik toplamların sayısını, iki kümenin eksik terimleriyle sınırlıyoruz.
-/
public section
namespace Ouyang
open Finset
open scoped Pointwise

private theorem first_by_weight {H : Finset ℕ} {k : ℕ} (w : ℕ → ℕ) (hk : k ≤ H.card) :
    ∃ F ⊆ H, F.card = k ∧ ∀ a ∈ F, ∀ b ∈ H, w b < w a → b ∈ F := by
  induction k generalizing H with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,hmin⟩ := exists_min_image H w (card_pos.mp (by omega))
    have he := card_erase_of_mem ha
    obtain ⟨F,hF,hc,hs⟩ := ih (H := H.erase a) (by omega)
    have hn : a ∉ F := fun hm => notMem_erase _ _ (hF hm)
    refine ⟨insert a F,insert_subset ha (hF.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hn,hc],?_⟩
    intro b hb c hc hlt
    rcases mem_insert.mp hb with rfl|hb
    · exact False.elim (hlt.not_ge (hmin _ hc))
    by_cases he : c = a
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (hs _ hb _ (mem_erase.mpr ⟨he,hc⟩) hlt))

/-- V'deki dört eleman, görünmeyen en az dört farklı konum gerektirir. -/
private theorem mirror_exclusion {V F : Finset ℕ} {j a b : ℕ}
    (hv : 4 ≤ V.card) (hf : F.card = 3)
    (ha : ∀ i ∈ V, i ≤ a → a-i ∈ F ∧ a-i < j)
    (hb : ∀ i ∈ V, a < i → b-i ∈ F ∧ j ≤ b-i ∧ i ≤ b) : False := by
  have hle : V.card ≤ F.card := by
    apply card_le_card_of_injOn (fun i => if i ≤ a then a-i else b-i)
    · intro i hi
      dsimp only
      split
      · exact (ha _ hi (by omega)).1
      · exact (hb _ hi (by omega)).1
    · intro i hi r hr he
      by_cases hi' : i ≤ a
      · have := ha _ hi hi'
        by_cases hr' : r ≤ a
        · simp only [ite_eq_left hi',ite_eq_left hr'] at he
          omega
        · have := hb _ hr (by omega)
          simp only [ite_eq_left hi',ite_eq_right hr'] at he
          omega
      · have := hb _ hi (by omega)
        by_cases hr' : r ≤ a
        · have := ha _ hr hr'
          simp only [ite_eq_right hi',ite_eq_left hr'] at he
          omega
        · have := hb _ hr (by omega)
          simp only [ite_eq_right hi',ite_eq_right hr'] at he
          omega
  omega

set_option maxHeartbeats 800000 in
theorem few_integer_holes {U V : Finset ℕ} {M L j : ℕ}
    (hu₀ : 0 ∈ U) (huM : M ∈ U) (hu : U ⊆ range (M+1))
    (hv₀ : 0 ∈ V) (hvL : L ∈ V) (hv : V ⊆ range (L+1))
    (hcore : ∀ i, j ≤ i → i < j+L → i ∈ U)
    (hv4 : 4 ≤ V.card) (hsmall : (U+V).card ≤ U.card+5) :
    M+1 ≤ U.card+2 := by
  by_contra! hbad
  let H := range (M+1) \ U
  let G := range (M+L+1) \ (U+V)
  let w (i : ℕ) := if i < j then i else M-i
  have hh : H.card + U.card = M+1 := (card_sdiff_add_card_eq_card hu).trans (card_range _)
  obtain ⟨F,hF,hF3,hstart⟩ := first_by_weight (k := 3) (H := H) w (by omega)
  have hV (i) (hi : i ∈ V) : i ≤ L := Nat.le_of_lt_succ (mem_range.mp (hv hi))
  have hU (i) (hi : i ∈ U) : i ≤ M := Nat.le_of_lt_succ (mem_range.mp (hu hi))
  have htotal : G.card + (U+V).card = M+L+1 := by
    refine (card_sdiff_add_card_eq_card ?_).trans (card_range _)
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_add.mp ha
    exact mem_range.mpr (by have := hV _ hc;have := hU _ hb;omega)
  let f (s : ℕ) := if s < j then s else s-L
  have hmiss (s : ℕ) (hs : s ∈ G) (i : ℕ) (hi : i ∈ V) (hi' : i ≤ s) :
      s-i ∉ U :=
    fun hm => (mem_sdiff.mp hs).2 (mem_add.mpr ⟨_,hm,i,hi,Nat.sub_add_cancel hi'⟩)
  have hside (s : ℕ) (hs : s ∈ G) : s < j ∨ j+2*L ≤ s := by
    by_contra! h
    by_cases h₁ : s < j+L
    · exact hmiss s hs 0 hv₀ (by omega) (hcore _ (by omega) (by omega))
    · exact hmiss s hs L hvL (by omega) (hcore _ (by omega) (by omega))
  have htarget (s : ℕ) (hs : s ∈ G) : f s ∈ H := by
    have h₁ := hside s hs
    have h₂ := mem_range.mp (mem_sdiff.mp hs).1
    unfold f
    split
    · have hM : j ≤ M+1 := by
        by_cases hl : L=0
        · have := card_le_card hv;rw [card_range] at this;omega
        exact (hU _ (hcore j le_rfl (by omega))).trans (by omega)
      exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),by simpa using hmiss s hs 0 hv₀ (by omega)⟩
    · exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),hmiss s hs L hvL (by omega)⟩
  have hfar : (G.filter fun s => f s ∉ F).card ≤ (H \ F).card := by
    apply card_le_card_of_injOn f
    · intro s hs
      exact mem_sdiff.mpr ⟨htarget _ (mem_filter.mp hs).1,(mem_filter.mp hs).2⟩
    · intro s hs t ht he
      have := hside _ (mem_filter.mp hs).1
      have := hside _ (mem_filter.mp ht).1
      unfold f at he
      split_ifs at he <;> omega
  let W := G.filter fun s => f s ∈ F
  have left (s : ℕ) (hs : s ∈ W) (hleft : s < j) :
      ∀ i ∈ V, i ≤ s → s-i ∈ F ∧ s-i < j := by
    intro i hi hi'
    obtain ⟨hG,hf⟩ := mem_filter.mp hs
    have hm := mem_range.mp (mem_sdiff.mp (hF hf)).1
    rw [show f s = s by simp [f,hleft]] at hf hm
    refine ⟨?_,by omega⟩
    by_cases h0 : i=0
    · simpa [h0] using hf
    exact hstart _ hf _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hmiss s hG i hi hi'⟩)
      (by simp only [w,ite_eq_left hleft,ite_eq_left (show s-i < j by omega)];omega)
  have right (s : ℕ) (hs : s ∈ W) (hright : j ≤ s) :
      ∀ i ∈ V, s ≤ M+i → s-i ∈ F ∧ j ≤ s-i ∧ i ≤ s := by
    intro i hi hi'
    obtain ⟨hG,hf⟩ := mem_filter.mp hs
    have h₁ := hside s hG
    have h₂ := hV _ hi
    rw [show f s = s-L by simp [f,not_lt.mpr hright]] at hf
    refine ⟨?_,by omega,by omega⟩
    by_cases h0 : i=L
    · rwa [h0]
    exact hstart _ hf _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hmiss s hG i hi (by omega)⟩)
      (by simp only [w,ite_eq_right (show ¬s-i < j by omega),ite_eq_right (show ¬s-L < j by omega)];omega)
  have bounds (s : ℕ) (hs : s ∈ W) : (s < j → s < L) ∧ (j ≤ s → M < s) := by
    constructor
    · intro hleft
      by_contra! hle
      exact mirror_exclusion (a := s) (b := s) (j := j) hv4 hF3 (left _ hs hleft)
        (fun i hi h => False.elim (by have := hV _ hi;omega))
    · intro hright
      by_contra! hle
      have hsub : V.card ≤ F.card := by
        apply card_le_card_of_injOn (fun i => s-i)
        · exact fun i hi => (right _ hs hright i hi (by omega)).1
        · intro i hi r hr he
          have := (right _ hs hright i hi (by omega)).2.2
          have := (right _ hs hright r hr (by omega)).2.2
          dsimp only at he
          omega
      omega
  have mixed (s t : ℕ) (hs : s ∈ W) (ht : t ∈ W) (hl : s < j) (hr : j ≤ t)
      (he : s = t-M) : False :=
    mirror_exclusion (a := s) (b := t) (j := j) hv4 hF3 (left _ hs hl)
      (fun i hi h => right _ ht hr i hi (by omega))
  have hnear : W.card ≤ (range (L+1) \ V).card := by
    apply card_le_card_of_injOn (fun s => if s < j then s else s-M)
    · intro s hs
      have ⟨hl,hr⟩ := bounds s hs
      have hG : s ∈ G := (mem_filter.mp hs).1
      have hlim := mem_range.mp (mem_sdiff.mp hG).1
      dsimp only
      split
      · exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun h =>
          (mem_sdiff.mp hG).2 (mem_add.mpr ⟨0,hu₀,s,h,zero_add _⟩)⟩
      · exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun h =>
          (mem_sdiff.mp hG).2 (mem_add.mpr ⟨M,huM,s-M,h,by omega⟩)⟩
    · intro s hs t ht he
      have := bounds _ hs
      have := bounds _ ht
      dsimp only at he
      split_ifs at he with hl hr hr
      · exact he
      · exact (mixed _ _ hs ht hl (by omega) he).elim
      · exact (mixed _ _ ht hs hr (by omega) he.symm).elim
      · omega
  have he : W.card + (G.filter fun s => f s ∉ F).card = G.card :=
    card_filter_add_card_filter_not (fun s => f s ∈ F)
  have := card_sdiff_add_card_eq_card hF
  have hV' := card_sdiff_add_card_eq_card hv
  rw [card_range] at hV'
  omega

end Ouyang
