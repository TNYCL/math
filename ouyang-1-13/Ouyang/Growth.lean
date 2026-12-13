module

public import Ouyang.Bounds
public import Mathlib.Tactic.Abel

/-!
Kaydırmaların dışarıda bıraktığı elemanları katman katman sayıyoruz.
Sabit bir A ve D için Hᵢ, A'nın en çok i elemanını D dışına taşıyan kaydırmalardır.
-/

@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B D T : Finset (ZMod p)}

/-- Kaydırılan küme. -/
def shifted (A : Finset (ZMod p)) (b : ZMod p) := A.image (fun a => a + b)

/-- A'nın b kadar kaydırıldıktan sonra D dışında kalan eleman sayısı. -/
def loss (A D : Finset (ZMod p)) (b : ZMod p) := (shifted A b \ D).card

@[simp] theorem shifted_card (A : Finset (ZMod p)) (b : ZMod p) :
    (shifted A b).card = A.card :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel h)

theorem loss_filter (A D : Finset (ZMod p)) (b : ZMod p) :
    loss A D b = (A.filter (fun a => a + b ∉ D)).card := by
  have he : shifted A b \ D = shifted (A.filter (fun a => a + b ∉ D)) b := by
    ext x
    simp only [shifted, mem_sdiff, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hn⟩
      exact ⟨a, ⟨ha, hn⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hn⟩
  rw [loss, he, shifted_card]

theorem triangle_diff (P Q R : Finset (ZMod p)) :
    (P \ R).card ≤ (P \ Q).card + (Q \ R).card := by
  have h : P \ R ⊆ P \ Q ∪ Q \ R := by
    intro z hz
    obtain ⟨hzp, hzr⟩ := mem_sdiff.mp hz
    by_cases hzq : z ∈ Q
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hzq, hzr⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hzp, hzq⟩)
  exact (card_le_card h).trans (card_union_le _ _)

theorem shift_pair (A : Finset (ZMod p)) (u v w : ZMod p) :
    (shifted A (u + v + -w) \ shifted A u).card =
    (shifted A v \ shifted A w).card := by
  have he : shifted A (u + v + -w) \ shifted A u =
      shifted (shifted A v \ shifted A w) (u + -w) := by
    ext x
    have hm (P : Finset (ZMod p)) (y z : ZMod p) :
        y ∈ shifted P z ↔ y + -z ∈ P := by
      simp only [shifted, mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa [add_assoc] using ha
      · intro hx
        exact ⟨_, hx, by simp [add_assoc]⟩
    simp only [hm, mem_sdiff]
    rw [show x + -(u + -w) + -w = x + -u by abel,
        show x + -(u + -w) + -v = x + -(u + v + -w) by abel]
  rw [he, shifted_card]

/-- Aynı iki kaydırmanın farkını eklemenin maliyeti.
Sağdaki |D| − |A| farkını doğal sayılarda taşma olmadan yazıyoruz. -/
theorem loss_three (A D : Finset (ZMod p)) (u v w : ZMod p) :
    loss A D (u + v + -w) + A.card ≤
    loss A D u + loss A D v + loss A D w + D.card := by
  have h₁ := triangle_diff (shifted A (u + v + -w)) (shifted A u) D
  rw [shift_pair] at h₁
  have h₂ := triangle_diff (shifted A v) D (shifted A w)
  have h₃ := card_sdiff_add_card_inter D (shifted A w)
  have h₄ := card_sdiff_add_card_inter (shifted A w) D
  rw [inter_comm] at h₃
  rw [shifted_card] at h₄
  unfold loss
  omega

variable [NeZero p]

/-- Bir kaydırma en fazla i elemanı kaçırıyorsa i. katmandadır. -/
def layer (A D : Finset (ZMod p)) (i : ℕ) :=
  univ.filter fun b => loss A D b ≤ i

@[simp] theorem mem_layer {i : ℕ} {b : ZMod p} :
    b ∈ layer A D i ↔ loss A D b ≤ i := by simp [layer]

theorem layer_mono (A D : Finset (ZMod p)) {i j : ℕ} (h : i ≤ j) :
    layer A D i ⊆ layer A D j :=
  fun _ hx => mem_layer.mpr ((mem_layer.mp hx).trans h)

theorem obstruction_layer (h : Avoids A B T) :
    B ⊆ layer A Tᶜ 1 := by
  intro b hb
  rw [mem_layer, loss_filter]
  simpa using h b hb

/-- Bir katmanla ilk katmandan iki kaydırmanın farkını topluyoruz. -/
theorem layer_growth (hp : p.Prime) {i step : ℕ} (hne : (layer A D i).Nonempty)
    (hb : B.Nonempty) (hsub : B ⊆ layer A D 1)
    (hstep : D.card + 2 ≤ A.card + step) :
    min p ((layer A D i).card + (B + (-B)).card - 1) ≤
      (layer A D (i + step)).card := by
  have h : layer A D i + (B + (-B)) ⊆ layer A D (i + step) := by
    intro x hx
    obtain ⟨u, hu, t, ht, rfl⟩ := mem_add.mp hx
    obtain ⟨v, hv, y, hy, rfl⟩ := mem_add.mp ht
    obtain ⟨w, hw, rfl⟩ := mem_neg.mp hy
    have h₀ := mem_layer.mp hu
    have h₁ := mem_layer.mp (hsub hv)
    have h₂ := mem_layer.mp (hsub hw)
    have h₃ := loss_three A D u v w
    rw [mem_layer, ← add_assoc]
    omega
  exact (ZMod.cauchy_davenport hp hne (hb.add hb.neg)).trans (card_le_card h)

omit [NeZero p] in
private theorem row_coverage (A D : Finset (ZMod p)) (b : ZMod p) :
    (∑ i ∈ range A.card, if loss A D b ≤ i then 1 else 0) =
      (A.filter (fun a => a + b ∈ D)).card := by
  have h : (range A.card).filter (fun i => loss A D b ≤ i) =
      Ico (loss A D b) A.card := by
    ext i
    simp [and_comm]
  rw [← card_filter, h, Nat.card_Ico, loss_filter]
  have hc := card_filter_add_card_filter_not (s := A) (fun a => a + b ∈ D)
  omega

private theorem column_coverage (a : ZMod p) (D : Finset (ZMod p)) :
    (∑ b : ZMod p, if a + b ∈ D then 1 else 0) = D.card := by
  rw [← card_filter]
  exact card_bij' (fun b _ => a + b) (fun d _ => -a + d)
    (fun _ hb => (mem_filter.mp hb).2)
    (fun d hd => mem_filter.mpr ⟨mem_univ _, by simpa [← add_assoc] using hd⟩)
    (fun b _ => by simp [← add_assoc]) (fun d _ => by simp [← add_assoc])

/-- Katmanların toplamı, A × D çiftlerinin sayısına tam olarak eşittir. -/
theorem layer_sum (A D : Finset (ZMod p)) :
    (∑ i ∈ range A.card, (layer A D i).card) = A.card * D.card := by
  simp only [layer, card_filter]
  rw [sum_comm]
  simp_rw [row_coverage A D, card_filter]
  rw [sum_comm]
  exact sum_const_nat fun a _ => column_coverage a D

omit [NeZero p] in
/-- Eksik toplamlarla sütunların yer değiştirmesi. Eksi işareti sayesinde
aynı B kümesi hiçbir yeniden sıralamaya gerek kalmadan kullanılabilir. -/
theorem avoids_dual (h : Avoids A B T) : Avoids (-T) B (-A) := by
  intro b hb
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨hxt, hxa⟩ := mem_filter.mp hx
  obtain ⟨hyt, hya⟩ := mem_filter.mp hy
  have hx' : -(x + b) ∈ A := by simpa using hxa
  have hy' : -(y + b) ∈ A := by simpa using hya
  have hw : -(x + b) + b ∈ T := by
    rw [show -(x + b) + b = -x by abel]
    simpa using hxt
  have hv : -(y + b) + b ∈ T := by
    rw [show -(y + b) + b = -y by abel]
    simpa using hyt
  have he := card_le_one.mp (h b hb) _ (mem_filter.mpr ⟨hx', hw⟩)
    _ (mem_filter.mpr ⟨hy', hv⟩)
  exact add_right_cancel (neg_injective he)


/-- Ardışık fark kümeleriyle, her adımda en az delta yeni kaydırma kazanılır.
Tüm cisim dolduğunda büyüme durabilir. -/
theorem layer_iterate (hp : p.Prime) {step delta : ℕ} (hb : B.Nonempty)
    (hsub : B ⊆ layer A D 1) (hstep : D.card + 2 ≤ A.card + step)
    (hdelta : delta + 1 ≤ (B + (-B)).card)
    (k : ℕ) :
    min p (B.card + k * delta) ≤ (layer A D (1 + k * step)).card := by
  induction k with
  | zero =>
    simpa using (min_le_right p B.card).trans (card_le_card hsub)
  | succ k ih =>
    have hne := hb.mono (hsub.trans (layer_mono A D (show 1 ≤ 1 + k * step by omega)))
    have hg := layer_growth hp hne hb hsub hstep
    rw [Nat.succ_mul, Nat.succ_mul, ← add_assoc 1 (k * step) step]
    omega

/-- Bu sayısal testte sol taraf sağ tarafı aşarsa engel bulunamaz. -/
theorem layer_test (hp : p.Prime) {step delta : ℕ}
    (hb : B.Nonempty) (hsub : B ⊆ layer A D 1)
    (hstep : D.card + 2 ≤ A.card + step)
    (hdelta : delta + 1 ≤ (B + (-B)).card) :
    (∑ i ∈ range (A.card - 1), min p (B.card + (i / step) * delta)) ≤
        A.card * D.card := by
  by_cases hz : A.card = 0
  · simp [hz]
  rw [← layer_sum A D]
  have he : (∑ i ∈ range A.card, (layer A D i).card) =
      (∑ i ∈ range (A.card - 1), (layer A D (i + 1)).card) + (layer A D 0).card := by
    conv => lhs; arg 1; rw [show A.card = (A.card - 1) + 1 by omega]
    rw [sum_range_succ']
  rw [he]
  apply Nat.le_add_right_of_le
  apply sum_le_sum
  intro i _
  have h := layer_iterate hp hb hsub hstep hdelta (i / step)
  have hle := Nat.div_mul_le_self i step
  exact h.trans (card_le_card (layer_mono _ _ (by omega)))

end Ouyang

