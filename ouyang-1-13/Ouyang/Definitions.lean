module

public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Data.ZMod.Basic

/-!
M. Ouyang, "On restricted sumsets with bounded degree relations",
arXiv:2503.09121v3, s. 4, Varsayım 1.13.
Boş satır kümesiyle ilgili sözel boşluğu esas iddiadan ayırıyoruz.
-/

@[expose] public section

namespace Ouyang
open Finset

variable {p : ℕ}

/-- Bir satırdaki tek yasak sütun çıkarıldıktan sonra elde edilen değerler. -/
def row (A : Finset (ZMod p)) (b col : ZMod p) : Finset (ZMod p) :=
  (A.erase col).image (fun a => a + b)

/-- Satırların birleşiminde tekrarlanan değerler bir kez sayılır. -/
def restricted (A B : Finset (ZMod p)) (f : ZMod p → ZMod p) : Finset (ZMod p) :=
  B.biUnion fun b => row A b (f b)

/-- Yalnızca B üzerindeki değerler önemlidir. Aynı sütun tekrar seçilebilir. -/
def ValidMap (A B : Finset (ZMod p)) (f : ZMod p → ZMod p) : Prop :=
  ∀ b ∈ B, f b ∈ A

/-- Doğal sayılarda kesilen çıkarma yerine eşdeğer toplamalı biçim. -/
def LowerBound (A B : Finset (ZMod p)) (f : ZMod p → ZMod p) : Prop :=
  A.card + B.card ≤ (restricted A B f).card + 3

/-- İki kümenin de boş olmadığı asıl araştırma sorusu. -/
def Conjecture : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (A B : Finset (ZMod p)) (f : ZMod p → ZMod p),
    A.Nonempty → B.Nonempty → B.card ≤ A.card → A.card + 2 * B.card ≤ p →
    ValidMap A B f → LowerBound A B f

/-- Satırsız duruma da izin veren yazılı biçim. -/
def LiteralStatement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (A B : Finset (ZMod p)) (f : ZMod p → ZMod p),
    B.card ≤ A.card → A.card + 2 * B.card ≤ p →
    ValidMap A B f → LowerBound A B f

/-- Arama sırasında tutulan aday. Her satırda en fazla bir sütun T'ye düşer. -/
def Avoids (A B T : Finset (ZMod p)) : Prop :=
  ∀ b ∈ B, (A.filter (fun a => a + b ∈ T)).card ≤ 1

/-- Üç kümenin büyüklüklerini eşitleyen karşı örnek koşulu. -/
def Obstruction (A B T : Finset (ZMod p)) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ B.card ≤ A.card ∧ A.card + 2 * B.card ≤ p ∧
  A.card + B.card + T.card = p + 4 ∧ Avoids A B T

variable {A B T : Finset (ZMod p)} {f : ZMod p → ZMod p}

@[simp] theorem mem_row {x b c : ZMod p} :
    x ∈ row A b c ↔ ∃ a ∈ A, a ≠ c ∧ a + b = x := by
  simp only [row, mem_image, mem_erase]
  constructor
  · rintro ⟨a, ⟨hne, ha⟩, he⟩
    exact ⟨a, ha, hne, he⟩
  · rintro ⟨a, ha, hne, he⟩
    exact ⟨a, ⟨hne, ha⟩, he⟩

@[simp] theorem mem_restricted {x : ZMod p} :
    x ∈ restricted A B f ↔ ∃ b ∈ B, ∃ a ∈ A, a ≠ f b ∧ a + b = x := by
  simp only [restricted, mem_biUnion, mem_row]

theorem row_subset {b : ZMod p} (hb : b ∈ B) : row A b (f b) ⊆ restricted A B f :=
  fun _ hx => mem_biUnion.mpr ⟨b, hb, hx⟩

theorem row_size {b c : ZMod p} (hc : c ∈ A) :
    (row A b c).card = A.card - 1 := by
  rw [row, card_image_of_injective _ (fun _ _ h => add_right_cancel h), card_erase_of_mem hc]

end Ouyang
