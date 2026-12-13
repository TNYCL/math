module

public import Ouyang.Cuts

/-! Satır kümesinin bir aritmetik dizinin içinden tek terim çıkarılarak elde edildiği durum. -/
@[expose] public section

namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T : Finset (ZMod p)} {u d : ZMod p} {h : ℕ} {f : ZMod p → ZMod p}

/-- Dizi, eksik terim ikinci yarısında kalacak yönde yazılır. -/
def SingleHole (B : Finset (ZMod p)) : Prop :=
  ∃ (u d : ZMod p) (h : ℕ), d ≠ 0 ∧ B.card ≤ 2 * h ∧ h < B.card ∧
    B = ((range (B.card + 1)).erase h).image (term u d)

/-- Her t için t-P(h) kümede, fakat t-P(0),...,t-P(h-1) kümenin dışında
ise bu h uzunluğundaki bloklar ayrık olmak zorundadır. -/
theorem pack_holes (hp : p.Prime)
    (V : Finset (ZMod p)) (hhit : ∀ t ∈ V, t - term u d h ∈ A)
    (hmiss : ∀ t ∈ V, ∀ i < h, t - term u d i ∉ A) :
    V.card * h + A.card ≤ p := by
  let : Fact p.Prime := ⟨hp⟩
  let block (q : ZMod p × ℕ) := q.1 - term u d q.2
  have order (t) (ht : t ∈ V) (s) (hs : s ∈ V) (i j : ℕ) (hj : j < h)
      (he : t - term u d i = s - term u d j) : j ≤ i := by
    by_contra! hlt
    apply hmiss t ht (h - j + i) (by omega)
    have eq : t - term u d (h - j + i) = s - term u d h := by
      unfold term at he ⊢
      rw [Nat.cast_add, Nat.cast_sub hj.le, add_mul, sub_mul]
      calc
        _ = t - (u + i * d) + j * d - h * d := by abel
        _ = _ := by rw [he]; abel
    rw [eq]
    exact hhit s hs
  have hinj : Set.InjOn block ↑(V ×ˢ range h) := by
    rintro ⟨t,i⟩ ha ⟨s,j⟩ hb he
    obtain ⟨ht, hi⟩ := mem_product.mp ha
    obtain ⟨hs, hj⟩ := mem_product.mp hb
    have hij := le_antisymm (order s hs t ht j i (mem_range.mp hi) he.symm)
      (order t ht s hs i j (mem_range.mp hj) he)
    change i = j at hij
    subst j
    exact Prod.ext (sub_left_inj.mp (show t - term u d i = s - term u d i from he)) rfl
  have hsub : (V ×ˢ range h).image block ⊆ Aᶜ := by
    intro y hy
    obtain ⟨⟨t,i⟩, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨ht, hi⟩ := mem_product.mp hi
    exact mem_compl.mpr (hmiss t ht i (mem_range.mp hi))
  have hbound := card_le_card hsub
  rw [card_image_of_injOn hinj, card_product, card_range, card_compl, ZMod.card] at hbound
  have ha := card_le_univ A
  rw [ZMod.card] at ha
  omega

/-- B'deki tek boşluğun iki yanından uzun olanı, olası bir ihlalin
tümleyeninde sığmayacak kadar çok yer gerektirir. -/
theorem no_single_hole_obstruction (hp : p.Prime) (ho : Obstruction A B T)
    (hhole : SingleHole B) : False := by
  have ⟨ha, hb, hsize, hcap, htotal, hav⟩ := ho
  obtain ⟨f, hf, hfails⟩ := failure_of_obstruction hp ho
  by_cases hsmall : B.card ≤ 3
  · exact hfails (at_most_three_rows hp hb hsize hcap hf hsmall)
  obtain ⟨u, d, h, hd, hlong, hh, he⟩ := hhole
  have hlen : B.card < p := by omega
  have hmem (i) (hi : i ≤ B.card) (hne : i ≠ h) : term u d i ∈ B := by
    nth_rw 1 [he]
    exact mem_image.mpr ⟨i, mem_erase.mpr ⟨hne, mem_range.mpr (by omega)⟩, rfl⟩
  have hspan (b) (hbm : b ∈ B) : ∃ i ≤ B.card, term u d i = b := by
    rw [he] at hbm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hbm
    exact ⟨i, Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2), rfl⟩
  have hfull (s : ZMod p) : ∃ a ∈ A, ∃ i < B.card, a + term u d i = s := by
    by_contra! he'
    exact hfails (rectifiable_bound (rectifiable_of_cut hp hd hlen hspan ⟨s, he'⟩)
      (by omega) hsize f)
  obtain ⟨g, _, hdis⟩ := map_of_avoids ha hav
  let C := B.erase (term u d B.card)
  let bad := C.image fun b => g b + b
  let V := T \ bad
  have hv : T.card + 1 ≤ V.card + B.card := by
    have hcard : bad.card ≤ C.card := card_image_le
    have hc : C.card = B.card - 1 :=
      card_erase_of_mem (hmem B.card le_rfl (by omega))
    have hdiff := card_sdiff_add_card_inter T bad
    have hle : (T ∩ bad).card ≤ bad.card := card_le_card inter_subset_right
    unfold V
    omega
  have hmiss (t) (ht : t ∈ V) (i) (hi : i < B.card) (hne : i ≠ h) :
      t - term u d i ∉ A := by
    intro hmem'
    obtain ⟨ht', hnot⟩ := mem_sdiff.mp ht
    have hbc : term u d i ∈ C := mem_erase.mpr
      ⟨fun e => hi.ne (term_inj hp hd (hi.trans hlen) hlen e), hmem i hi.le hne⟩
    have hne' : t - term u d i ≠ g (term u d i) := by
      intro e
      exact hnot (mem_image.mpr ⟨term u d i, hbc, by rw [← e, sub_add_cancel]⟩)
    exact disjoint_left.mp hdis (mem_restricted.mpr
      ⟨_, hmem i hi.le hne, _, hmem', hne', sub_add_cancel _ _⟩) ht'
  have hhit (t) (ht : t ∈ V) : t - term u d h ∈ A := by
    obtain ⟨a, ha', i, hi, rfl⟩ := hfull t
    by_cases he' : i = h
    · subst i
      simpa
    · exact (hmiss _ ht i hi he' (by simpa)).elim
  have hpack := pack_holes hp V hhit (fun t ht i hi => hmiss t ht i (hi.trans hh) hi.ne)
  have hT : B.card + 4 ≤ T.card := by omega
  have bound := Nat.mul_le_mul_left V.card hlong
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at bound
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 5 ≤ V.card by omega)
  have expand : V.card * B.card = 5 * B.card + r * B.card := by rw [hr, add_mul]
  have := Nat.mul_le_mul_left r (show 2 ≤ B.card by omega)
  omega

/-- B kümesi içinden tek bir terim çıkarılmış bir aritmetik dizi olduğunda sonuç. -/
theorem single_hole_bound (hp : p.Prime) (hb : B.Nonempty) (hsize : B.card ≤ A.card)
    (hcap : A.card + 2 * B.card ≤ p) (hhole : SingleHole B) : LowerBound A B f := by
  by_contra hbad
  obtain ⟨T, ht⟩ := obstruction_of_failure hp
    (card_pos.mp (hb.card_pos.trans_le hsize)) hb hsize hcap hbad
  exact no_single_hole_obstruction hp ht hhole

end Ouyang
