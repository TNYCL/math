module

public import Ouyang.Linear

/-! Her satırda r hücreye kadar izin verilen sayım için doğrusal hata sınırı. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p r n x y c L : ℕ} {A B T : Finset (ZMod p)}

private theorem large_peak (hr : 1 ≤ r) (hx : n ≤ x) (hy : x ≤ y)
    (hy' : y ≤ p) (hbad : p + 5*r < x + y + n)
    (havg : x * y + n*c ≤ n*r + p*c) : x < 2*c ∧ r < c := by
  have hgt : x < 2*c := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right (p-n) h
    have h₂ := Nat.mul_le_mul_left x (show p+5*r+1 ≤ x+y+n by omega)
    have h₃ := Nat.mul_le_mul_left r hx
    have h₄ := Nat.mul_le_mul_left x hy
    have h₅ := Nat.sub_add_cancel (show n ≤ p by omega)
    nlinarith [congrArg (fun k => x*k) h₅,congrArg (fun k => c*k) h₅]
  exact ⟨hgt, by omega⟩

private theorem excess_contradiction (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hx : n ≤ x) (hy : x ≤ y) (hc : c ≤ x) (hhalf : x < 2*c)
    (hbad : p + 5*r < x + y + n) (hL : L+c = y+r)
    (hm : x * L + (c+x+r) * (x*y) + n*(c*(x+r)) ≤
      x*y + x*x*L + p*(c*(x+r)) + n*(r*(c+x))) : False := by
  have h₁ := Nat.mul_le_mul_right (c*(x+r)) (show p+5*r+1 ≤ x+y+n by omega)
  have h₂ := Nat.mul_le_mul_right (r*(c+x)) hx
  have h₃ := Nat.mul_le_mul_right (x*r) hhalf.le
  have h₄ : x*c*r + y*x*r ≥ x*x*r + y*c*r := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hy
    have h₀ := Nat.mul_le_mul_right (a*r) hc
    rw [ha]
    nlinarith
  have h₅ : 0 < r*x := Nat.mul_pos hr (by omega)
  nlinarith [congrArg (fun k => x*x*k) hL,congrArg (fun k => x*k) hL]

theorem bounded_hits_side (hp : p.Prime) (hb : B.Nonempty) (hr : 1 ≤ r)
    (hx : B.card ≤ A.card) (hy : A.card ≤ T.card)
    (h : ∀ b ∈ B, hits A T b ≤ r) :
    A.card + T.card + B.card ≤ p + 5*r := by
  let : NeZero p := ⟨hp.ne_zero⟩
  by_contra! hbad
  have hy' := card_le_univ T
  rw [ZMod.card] at hy'
  obtain ⟨s, _, hsm⟩ := exists_max_image univ (hits A T) univ_nonempty
  let c := hits A T s
  have hmax (b) : hits A T b ≤ c := hsm b (mem_univ _)
  obtain ⟨hhalf,hc'⟩ := large_peak hr hx hy hy' hbad (max_hits_bound h hmax)
  have hc : c ≤ A.card := hits_le A T s
  obtain ⟨L, heL⟩ := Nat.exists_eq_add_of_le (show c ≤ T.card + r by omega)
  have hL : L + c = T.card + r := by omega
  have hupper := moment_upper hp hb h hc' ⟨s,rfl⟩ hL
  have hw := weight_sum r hmax hc
  have hwB := weight_on_rows h hc'.le
  rw [← sum_add_sum_compl B (fun v => weight r c A.card (hits A T v))] at hw
  exact excess_contradiction hr hb.card_pos hx hy hc hhalf hbad hL (by omega)

theorem hits_reverse (A T : Finset (ZMod p)) (b : ZMod p) :
    hits T A (-b) = hits A T b := by
  unfold hits
  apply card_bij' (fun t _ => t + -b) (fun a _ => a+b)
  · intro t ht
    obtain ⟨ht,ha⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ha, by simpa [add_assoc]⟩
  · intro a ha
    obtain ⟨ha,ht⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ht, by simpa [add_assoc]⟩
  · intro t _
    abel
  · intro a _
    abel

/-- İki taraf da satır sayısından küçük değilse ve bütün seçili farkların
temsil sayısı en çok r ise üç büyüklüğün toplamı p+5r'yi geçemez. -/
theorem bounded_hits (hp : p.Prime) (hb : B.Nonempty) (hr : 1 ≤ r)
    (hx : B.card ≤ A.card) (hy : B.card ≤ T.card)
    (h : ∀ b ∈ B, hits A T b ≤ r) :
    A.card + T.card + B.card ≤ p + 5*r := by
  rcases le_total A.card T.card with hle|hle
  · exact bounded_hits_side hp hb hr hx hle h
  · have h' (b) (hb' : b ∈ -B) : hits T A b ≤ r := by
      obtain ⟨v,hv,rfl⟩ := mem_neg.mp hb'
      rw [hits_reverse]; exact h _ hv
    have hrev := bounded_hits_side hp hb.neg hr (by rwa [card_neg]) hle h'
    rw [card_neg] at hrev
    omega

/-- A ve A+d ortak satırlara yerleştirilince satır başına en çok iki
yasak hücre oluşur. Böylece B'nin kısa bir ötelemesi A'yı da sınırlar. -/
theorem shift_control (hp : p.Prime) (hx : B.card ≤ A.card) (hy : B.card ≤ T.card)
    (htotal : A.card + B.card + T.card = p+4) (h : Avoids A B T)
    (d : ZMod p) (hd : loss B B d < B.card) :
    loss A A d ≤ loss B B d + 6 := by
  let C := B.filter fun b => b+d ∈ B
  let U := shifted A d ∪ A
  have hc : C.card + loss B B d = B.card := hits_loss B B d
  have hu : loss A A d + A.card = U.card := card_sdiff_add_card _ _
  have hpairs (b) (hb : b ∈ C) : hits U T b ≤ 2 := by
    obtain ⟨hb,hbd⟩ := mem_filter.mp hb
    have h₁ : hits A T b ≤ 1 := h b hb
    have h₂ : hits A T (b+d) ≤ 1 := h _ hbd
    have he : shifted U b = shifted A (b+d) ∪ shifted A b := by
      unfold U
      rw [shifted_singleton, union_add, shifted_singleton A d, add_assoc,
        singleton_add_singleton, add_comm d b, shifted_singleton, shifted_singleton]
    rw [hits_inter, he, union_inter_distrib_right]
    rw [hits_inter] at h₁ h₂
    exact (card_union_le _ _).trans (by omega)
  have hbound := bounded_hits hp (show C.Nonempty from card_pos.mp (by omega))
    (by decide : 1 ≤ 2) (by omega) (by omega) hpairs
  omega

theorem obstruction_shift (hp : p.Prime) (ho : Obstruction A B T)
    (d : ZMod p) (hd : loss B B d < B.card) :
    loss A A d ≤ loss B B d + 6 ∧ loss T T d ≤ loss B B d + 6 := by
  have ⟨_,_,hx,hcap,he,h⟩ := ho
  refine ⟨shift_control hp hx (by omega) he h d hd, ?_⟩
  have hrev : Avoids T (-B) A := by
    intro b hb
    obtain ⟨v,hv,rfl⟩ := mem_neg.mp hb
    exact (hits_reverse A T v).trans_le (h v hv)
  have hl : loss (-B) (-B) d = loss B B d := by
    have hset : shifted (-B) d \ (-B) = -(shifted B (-d) \ B) := by
      ext z
      simp only [mem_sdiff, shifted, mem_image, mem_neg]
      constructor
      · rintro ⟨⟨_,⟨b,hb,rfl⟩,rfl⟩,hn⟩
        refine ⟨b + -d, ⟨⟨b,hb,rfl⟩,fun h => hn ⟨_,h,by abel⟩⟩,by abel⟩
      · rintro ⟨_,⟨⟨b,hb,rfl⟩,hn⟩,rfl⟩
        refine ⟨⟨-b,⟨b,hb,rfl⟩,by abel⟩,?_⟩
        rintro ⟨v,hv,he'⟩
        exact hn (neg_injective he' ▸ hv)
    rw [loss,hset,card_neg,← loss,loss_self_neg]
  have hbound := shift_control hp (B := -B) (A := T) (T := A)
    (by rw [card_neg]; omega) (by rw [card_neg]; omega) (by rw [card_neg]; omega)
    hrev d (by rw [hl,card_neg]; exact hd)
  rwa [hl] at hbound

end Ouyang
