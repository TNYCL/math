module

public import Ouyang.Bonus

/-! Kesişim sayısının bir yönde yavaş değişmesi, uçlara yakın
çok sayıda kaydırma bulunmasını gerektirir. -/
@[expose] public section

namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} [NeZero p] {X Y B : Finset (ZMod p)} {d : ZMod p} {s k c : ℕ}

def below (F : ZMod p → ℕ) (m : ℕ) := univ.filter fun z => F z ≤ m

@[simp] theorem mem_below {F : ZMod p → ℕ} {z : ZMod p} {m : ℕ} :
    z ∈ below F m ↔ F z ≤ m := by simp [below]

theorem three_steps (hp : p.Prime) (hodd : 2 < p) (hd : d ≠ 0) :
    ({0,d,-d} : Finset (ZMod p)).card = 3 := by
  have hne : d ≠ -d := by
    intro he
    let : NeZero d := ⟨hd⟩
    have hv := ZMod.val_neg_of_ne_zero d
    have hlt := ZMod.val_lt d
    have := hp.eq_two_or_odd
    rw [← he] at hv
    omega
  exact card_eq_three.mpr ⟨0,d,-d,hd.symm,(neg_ne_zero.mpr hd).symm,hne,rfl⟩

theorem gradual_growth (hp : p.Prime) (hodd : 2 < p) (hd : d ≠ 0)
    {F : ZMod p → ℕ} {m : ℕ} (hb : B.Nonempty) (hsub : ∀ u ∈ B, F u ≤ m)
    (hmove : ∀ u v : ZMod p, v = d ∨ v = -d → F (u+v) ≤ F u + s) (i : ℕ) :
    min p (B.card + 2*i) ≤ (below F (m+i*s)).card := by
  induction i with
  | zero =>
    have h : B ⊆ below F m := fun _ hu => mem_below.mpr (hsub _ hu)
    simpa using (min_le_right p B.card).trans (card_le_card h)
  | succ i ih =>
    have hinc : below F (m+i*s) + ({0,d,-d} : Finset (ZMod p)) ⊆
        below F (m+(i+1)*s) := by
      intro z hz
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
      have hh := mem_below.mp hu
      rw [mem_below, add_mul,one_mul]
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|hv
      · rw [add_zero]
        omega
      · have := hmove u v hv
        omega
    have h₁ := hb.card_pos
    have hne : (below F (m+i*s)).Nonempty := card_pos.mp (by omega)
    have hcd := (ZMod.cauchy_davenport hp hne (insert_nonempty _ _)).trans (card_le_card hinc)
    rw [three_steps hp hodd hd] at hcd
    omega

omit [NeZero p] in
theorem hits_gradual (hs : loss X X d ≤ s) (Y : Finset (ZMod p)) (u v : ZMod p)
    (hv : v = d ∨ v = -d) : hits X Y (u+v) ≤ hits X Y u + s := by
  have hl : loss X X v ≤ s := hv.elim (by rintro rfl; exact hs)
    (fun he => by rwa [he,loss_self_neg])
  exact (hits_shift _ _ _ _).1.trans (by omega)

theorem near_peak (hp : p.Prime) (hodd : 2 < p) (hd : d ≠ 0) (hs : loss X X d ≤ s)
    (hpeak : ∃ z, hits X Y z = c) (j : ℕ) :
    min p (1+2*j) ≤ (below (fun b => c - hits X Y b) (j*s)).card := by
  obtain ⟨z,hz⟩ := hpeak
  let F := fun b => c-hits X Y b
  have hmove (u v : ZMod p) (hv : v = d ∨ v = -d) : F (u+v) ≤ F u + s := by
    have hneg : -v = d ∨ -v = -d := by
      rcases hv with rfl|he
      · exact .inr rfl
      · rw [he,neg_neg]; exact .inl rfl
    have hh := hits_gradual hs Y (u+v) (-v) hneg
    rw [add_assoc,add_neg_cancel,add_zero] at hh
    unfold F
    omega
  have hs' : ∀ u ∈ ({z} : Finset (ZMod p)), F u ≤ 0 := by simp [F,hz]
  simpa [F] using gradual_growth hp hodd hd (singleton_nonempty z) hs' hmove j

/-- 1'dan başlayıp s büyüklüğünde k adım gidince, 1+ks'ye kadar
olan katmanların toplamına en az snk + sk(k−1) katkı gelir. -/
theorem ramp_mass (hp : p.Prime) (hodd : 2 < p) (hd : d ≠ 0) (hs : loss X X d ≤ s)
    (hb : B.Nonempty) (h : Avoids X B Y) (hk : B.card + 2*k ≤ p) :
    s*(k*B.card+k*(k-1)) ≤ ∑ z : ZMod p, (1+k*s-hits X Y z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := ih (by omega)
    have hg := gradual_growth hp hodd hd hb (F := hits X Y) (m := 1) h (hits_gradual hs Y) k
    rw [min_eq_right (by omega)] at hg
    have he (z : ZMod p) :
        (1+k*s-hits X Y z) + (if hits X Y z ≤ 1+k*s then s else 0) ≤
        1+(k+1)*s-hits X Y z := by
      rw [add_mul,one_mul]
      split <;> omega
    have hle := sum_le_sum (s := univ) (fun z _ => he z)
    rw [sum_add_distrib, ← sum_filter, sum_const,smul_eq_mul] at hle
    have hgain := Nat.mul_le_mul_right s hg
    have hid : (k+1)*B.card+(k+1)*(k+1-1) = k*B.card+k*(k-1)+(B.card+2*k) := by
      rcases k with _|k <;> simp; ring
    rw [hid,mul_add s, Nat.mul_comm s (B.card+2*k)]
    unfold below at hgain
    omega

theorem peak_mass (hp : p.Prime) (hodd : 2 < p) (hd : d ≠ 0) (hs : loss X X d ≤ s)
    (hb : B.Nonempty) (h : Avoids X B Y) (hk : B.card + 2*k ≤ p)
    (hmax : ∀ z, hits X Y z ≤ c) (hc : 1+k*s ≤ c) :
    X.card*Y.card + (B.card+2*k)*c ≤ p*c + B.card+2*k+s*k*(k+1) := by
  have h₀ := ramp_mass hp hodd hd hs hb h hk
  have hg := gradual_growth hp hodd hd hb (F := hits X Y) (m := 1) h (hits_gradual hs Y) k
  rw [min_eq_right hk] at hg
  let a := c - (1+k*s)
  have he (z : ZMod p) : hits X Y z + (1+k*s-hits X Y z) +
      (if hits X Y z ≤ 1+k*s then a else 0) ≤ c := by
    have := hmax z
    unfold a
    split <;> omega
  have hle := sum_le_sum (s := univ) (fun z _ => he z)
  rw [sum_add_distrib, sum_add_distrib,hits_sum, ← sum_filter, sum_const,
      sum_const,smul_eq_mul,smul_eq_mul,card_univ,ZMod.card] at hle
  have hgain := Nat.mul_le_mul_right a hg
  unfold below at hgain
  have heq : (B.card+2*k)*c + 0 =
      (B.card+2*k)*a + s*(k*B.card+k*(k-1))+B.card+2*k+s*k*(k+1) := by
    have hh : c = a+(1+k*s) := (Nat.sub_add_cancel hc).symm
    rw [hh]
    rcases k with _|k <;> simp <;> ring
  omega

end Ouyang
