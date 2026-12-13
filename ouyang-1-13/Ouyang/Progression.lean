module

public import Ouyang.Path
public import Mathlib.Algebra.Field.ZMod

/-! Bir sıfırdan farklı adımda tek parça olan kümeler. -/
@[expose] public section

namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B T : Finset (ZMod p)} {d : ZMod p} {f : ZMod p → ZMod p}

/-- d kadar kaydırıldığında en çok bir yeni nokta eklenen küme.
Sonlu asal cisimde, boş olmayan özaltkümeler için bu bir aritmetik dizidir. -/
def OneRun (A : Finset (ZMod p)) (d : ZMod p) : Prop := d ≠ 0 ∧ loss A A d ≤ 1

theorem loss_reverse (A : Finset (ZMod p)) (d : ZMod p) :
    (A \ shifted A d).card = loss A A d := by
  have h := card_sdiff_add_card_inter A (shifted A d)
  have h' := card_sdiff_add_card_inter (shifted A d) A
  rw [shifted_card, inter_comm] at h'
  unfold loss
  omega

/-- Sıradan toplam kümesindeki boş bir nokta çevrimi keser.
Bu kesimden başlayınca sütunların göreli konumları her satırda aynıdır. -/
theorem rectifiable_of_run (hp : p.Prime) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : OneRun A d) (hgap : ∃ s, s ∉ A + B) : Rectifiable A B := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨s, hs⟩ := hgap
  obtain ⟨hd, hrun⟩ := h
  let pos : ZMod p → ZMod p := fun z => (z - s) * d⁻¹
  have start (b) (hbm : b ∈ B) :
      ∃ u ∈ A \ shifted A d, ∀ a ∈ A, (pos (u + b)).val ≤ (pos (a + b)).val := by
    obtain ⟨u, hu, hmin⟩ := exists_min_image A (fun a => (pos (a + b)).val) ha
    refine ⟨u, mem_sdiff.mpr ⟨hu, ?_⟩, hmin⟩
    intro hprev
    obtain ⟨v, hv, hvu⟩ := mem_image.mp hprev
    have hne : u + b ≠ s := fun he => hs (mem_add.mpr ⟨u, hu, b, hbm, he⟩)
    have hp₀ : 0 < (pos (u + b)).val :=
      ZMod.val_pos.mpr (mul_ne_zero (sub_ne_zero.mpr hne) (inv_ne_zero hd))
    have he : pos (v + b) = pos (u + b) - 1 := by
      unfold pos
      rw [← hvu, show v + d + b - s = v + b - s + d by abel, add_mul, mul_inv_cancel₀ hd]
      abel
    have hle : (1 : ZMod p).val ≤ (pos (u + b)).val := by rw [ZMod.val_one]; omega
    have h₀ : (pos (u + b)).val ≤ (pos (v + b)).val := hmin v hv
    rw [he, ZMod.val_sub hle, ZMod.val_one] at h₀
    omega
  obtain ⟨b₀, hb₀⟩ := hb
  obtain ⟨u, hu, _⟩ := start b₀ hb₀
  have hsmall : (A \ shifted A d).card ≤ 1 := by rw [loss_reverse]; exact hrun
  refine ⟨fun z => (pos z).val, fun a => ((a - u) * d⁻¹).val,
    fun b => (pos (u + b)).val, ?_, ?_, ?_⟩
  · intro a c he
    have h₀ : a - u = c - u := mul_right_cancel₀ (inv_ne_zero hd) (ZMod.val_injective p he)
    simpa using h₀
  · intro b c he
    have h₀ : u + b - s = u + c - s :=
      mul_right_cancel₀ (inv_ne_zero hd) (ZMod.val_injective p he)
    simpa using h₀
  · intro a ha' b hb'
    obtain ⟨v, hv, hvmin⟩ := start b hb'
    have huv := card_le_one.mp hsmall u hu v hv
    subst v
    have hle := hvmin a ha'
    have eq : (a - u) * d⁻¹ = pos (a + b) - pos (u + b) := by
      unfold pos
      rw [← sub_mul, show a + b - s - (u + b - s) = a - u by abel]
    change (pos (a + b)).val = ((a - u) * d⁻¹).val + (pos (u + b)).val
    rw [eq, ZMod.val_sub hle, Nat.sub_add_cancel hle]

/-- Eşitsizliği bozabilecek bir örnekte ne satırlar ne de sütunlar
tek bir aritmetik diziden oluşabilir. -/
theorem no_run_obstruction (hp : p.Prime) (h : Obstruction A B T)
    (hr : OneRun A d ∨ OneRun B d) : False := by
  have ⟨ha, hb, hsize, hcap, _, _⟩ := h
  obtain ⟨f, hf, hbad⟩ := failure_of_obstruction hp h
  by_cases hsmall : B.card ≤ 3
  · exact hbad (at_most_three_rows hp hb hsize hcap hf hsmall)
  have hgap := obstruction_gap hp h
  have hrect : Rectifiable A B := by
    rcases hr with hr | hr
    · exact rectifiable_of_run hp ha hb hr hgap
    · rw [add_comm] at hgap
      exact (rectifiable_of_run hp hb ha hr hgap).symm
  exact hbad (rectifiable_bound hrect (by omega) hsize f)

/-- İki kümeden herhangi biri bir aritmetik dizi olduğunda 1.13 geçerlidir. -/
theorem one_run_bound (hp : p.Prime) (hb : B.Nonempty) (hsize : B.card ≤ A.card)
    (hcap : A.card + 2 * B.card ≤ p) (hr : OneRun A d ∨ OneRun B d) :
    LowerBound A B f := by
  by_contra hbad
  obtain ⟨T, ht⟩ := obstruction_of_failure hp
    (card_pos.mp (hb.card_pos.trans_le hsize)) hb hsize hcap hbad
  exact no_run_obstruction hp ht hr

end Ouyang
