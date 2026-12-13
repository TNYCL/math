module

public import Ouyang.Reduction

/-! Her asal için geçerli kısıtlar. Bu sonuçlar hiçbir tarama çıktısını kullanmaz. -/

public section

namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B T : Finset (ZMod p)} {f : ZMod p → ZMod p}

/-- Tek bir satır, A'nın eleman sayısının bir eksiği kadar değer verir. -/
theorem single_row_bound (hB : B.Nonempty) (hf : ValidMap A B f) :
    A.card - 1 ≤ (restricted A B f).card := by
  obtain ⟨b, hb⟩ := hB
  calc
    _ = (row A b (f b)).card := (row_size (hf b hb)).symm
    _ ≤ _ := card_le_card (row_subset hb)

/-- En az üç satır ve yeterli alan olduğunda tek satırın verdiği sınır
iyileşir. Eşitlikte her satır aynı değer kümesini verir, böylece S − B ⊆ A. -/
theorem three_or_more (hp : p.Prime) (hsize : B.card ≤ A.card)
    (hcap : A.card < p) (hn : 3 ≤ B.card) (hf : ValidMap A B f) :
    A.card ≤ (restricted A B f).card := by
  by_contra! h
  have hb : B.Nonempty := card_pos.mp (by omega)
  have hrow := single_row_bound hb hf
  have hs : (restricted A B f).Nonempty := card_pos.mp (by omega)
  have hsub : restricted A B f + (-B) ⊆ A := by
    intro x hx
    obtain ⟨s, hsm, t, ht, rfl⟩ := mem_add.mp hx
    obtain ⟨b, hbm, rfl⟩ := mem_neg.mp ht
    have eqrow : row A b (f b) = restricted A B f := by
      apply eq_of_subset_of_card_le (row_subset hbm)
      rw [row_size (hf b hbm)]
      omega
    rw [← eqrow] at hsm
    obtain ⟨a, ha, _, rfl⟩ := mem_row.mp hsm
    simpa using ha
  have hc := (ZMod.cauchy_davenport hp hs hb.neg).trans (card_le_card hsub)
  rw [card_neg] at hc
  omega

/-- Varsayım en çok üç satır için tüm asallarda geçerlidir. -/
theorem at_most_three_rows (hp : p.Prime) (hb : B.Nonempty)
    (hsize : B.card ≤ A.card) (hcap : A.card + 2 * B.card ≤ p)
    (hf : ValidMap A B f) (hn : B.card ≤ 3) : LowerBound A B f := by
  unfold LowerBound
  by_cases h3 : 3 ≤ B.card
  · have h := three_or_more hp hsize (by omega) h3 hf
    omega
  · have h := single_row_bound hb hf
    omega

/-- Yasaklanan sütunlar en fazla iki farklı değer alıyorsa kalan sütunlara
doğrudan Cauchy–Davenport uygulanabilir. -/
theorem at_most_two_columns (hp : p.Prime) (hb : B.Nonempty)
    (hsize : B.card ≤ A.card) (hcap : A.card + 2 * B.card ≤ p)
    (hf : ValidMap A B f) (himage : (B.image f).card ≤ 2) : LowerBound A B f := by
  by_cases hsmall : B.card ≤ 3
  · exact at_most_three_rows hp hb hsize hcap hf hsmall
  have hdiff := le_card_sdiff (B.image f) A
  have hne : (A \ B.image f).Nonempty := card_pos.mp (by omega)
  have hsub : (A \ B.image f) + B ⊆ restricted A B f := by
    intro x hx
    obtain ⟨a, ha, b, hbm, rfl⟩ := mem_add.mp hx
    obtain ⟨ha, hout⟩ := mem_sdiff.mp ha
    exact mem_restricted.mpr ⟨b, hbm, a, ha, fun heq => hout (mem_image.mpr ⟨b, hbm, heq.symm⟩), rfl⟩
  have hc := (ZMod.cauchy_davenport hp hne hb).trans (card_le_card hsub)
  unfold LowerBound
  omega

/-- T ile kesişen satırların sayısı en az üçtür. Bu sonuç aramada satırları
0 ve 1'e taşımak için gereken iki farklı satırın varlığını da sağlar. -/
theorem three_active_rows (hp : p.Prime) (h : Obstruction A B T) :
    3 ≤ (B ∩ (T + (-A))).card := by
  have ⟨ha, hb, _, hcap, htotal, _⟩ := h
  let : NeZero p := ⟨hp.ne_zero⟩
  have ht : T.Nonempty := card_pos.mp (by omega)
  have hd := ZMod.cauchy_davenport hp ht ha.neg
  rw [card_neg] at hd
  have hsum := card_union_add_card_inter B (T + (-A))
  have hu := card_le_univ (B ∪ (T + (-A)))
  rw [ZMod.card] at hu
  have hbpos := hb.card_pos
  -- Bir ya da iki satır, engel oluşturamaz.
  by_cases hn : B.card ≤ 3
  · obtain ⟨f, hf, hbad⟩ := failure_of_obstruction hp h
    exact (hbad (at_most_three_rows hp hb h.2.2.1 hcap hf hn)).elim
  · omega

end Ouyang
