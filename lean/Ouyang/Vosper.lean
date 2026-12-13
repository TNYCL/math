module

public import Ouyang.Progression

/-!
The direction of Vosper’s theorem needed here. Choose a smallest second set attaining equality
in Cauchy–Davenport and compare two translates.
-/

@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {P Q U V : Finset (ZMod p)}

theorem shifted_singleton (P : Finset (ZMod p)) (u : ZMod p) :
    shifted P u = P + {u} := by
  ext z
  simp only [shifted, mem_image, mem_add, mem_singleton, exists_eq_left]

theorem shifted_pair (P : Finset (ZMod p)) (u v : ZMod p) :
    P + {u, v} = shifted P u ∪ shifted P v := by
  rw [shifted_singleton, shifted_singleton, ← Finset.add_union]
  simp

theorem shifted_subset_add {u : ZMod p} (hu : u ∈ Q) : shifted P u ⊆ P + Q := by
  rw [shifted_singleton]
  exact Finset.add_subset_add_left (singleton_subset_iff.mpr hu)

/--
Two sets of size at least two attain the Cauchy–Davenport bound and miss at least two sums.
-/
def Critical (P Q : Finset (ZMod p)) : Prop :=
  2 ≤ P.card ∧ 2 ≤ Q.card ∧ (P + Q).card + 1 = P.card + Q.card ∧
    (P + Q).card + 2 ≤ p

/-- A smallest set forming a critical pair with P. -/
def Atom (P Q : Finset (ZMod p)) : Prop :=
  Critical P Q ∧ ∀ V, Critical P V → Q.card ≤ V.card

/-- Two distinct translates meet in at most one point. -/
def Thin (Q : Finset (ZMod p)) : Prop :=
  ∀ u v, u ≠ v → (shifted Q u ∩ shifted Q v).card ≤ 1

theorem Critical.symm (h : Critical P Q) : Critical Q P := by
  unfold Critical at *
  rw [add_comm Q P, Nat.add_comm Q.card]
  exact ⟨h.2.1, h.1, h.2.2⟩

private theorem atom_exists (h : Critical P Q) : ∃ V, Atom P V := by
  classical
  have hex : ∃ n, ∃ V, Critical P V ∧ V.card = n := ⟨_, Q, h, rfl⟩
  obtain ⟨V, hv, he⟩ := Nat.find_spec hex
  exact ⟨V, hv, fun U hu => he ▸ Nat.find_min' hex ⟨U, hu, rfl⟩⟩

private theorem atom_size (hp : p.Prime) (h : Atom P Q) : Q.card + (P + Q).card ≤ p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have ⟨ha, hb, he, hc⟩ := h.1
  let R := -((P + Q)ᶜ)
  have hr : R.card = p - (P + Q).card := by
    unfold R
    rw [card_neg, card_compl, ZMod.card]
  have hsub : P + R ⊆ (-Q)ᶜ := by
    intro z hz
    obtain ⟨a, ham, r, hrm, rfl⟩ := mem_add.mp hz
    obtain ⟨s, hsm, rfl⟩ := mem_neg.mp hrm
    apply mem_compl.mpr
    intro hm
    obtain ⟨b, hbm, hab⟩ := mem_neg.mp hm
    apply mem_compl.mp hsm
    exact mem_add.mpr ⟨a, ham, b, hbm, by
      calc
        a + b = a + -(-b) := by simp
        _ = s := by rw [hab]; abel⟩
  have hupper := card_le_card hsub
  rw [card_compl, ZMod.card, card_neg] at hupper
  have hlower := ZMod.cauchy_davenport hp
    (show P.Nonempty from card_pos.mp (by omega)) (show R.Nonempty from card_pos.mp (by omega))
  have hmin := h.2 R ⟨ha, by omega, by omega, by omega⟩
  omega

private theorem atom_intersection (hp : p.Prime) (h : Atom P Q)
    (hu : U.card = Q.card) (hv : V.card = Q.card)
    (hpu : (P + U).card = (P + Q).card) (hpv : (P + V).card = (P + Q).card)
    (hdiff : Q.card < (U ∪ V).card) : (U ∩ V).card ≤ 1 := by
  by_contra! h₂
  have ⟨ha, hb, he, hc⟩ := h.1
  have hsize := atom_size hp h
  have hsum := card_union_add_card_inter U V
  have hright := card_union_add_card_inter (P + U) (P + V)
  rw [← Finset.add_union] at hright
  have hsub : P + (U ∩ V) ⊆ (P + U) ∩ (P + V) :=
    subset_inter (Finset.add_subset_add_left inter_subset_left)
      (Finset.add_subset_add_left inter_subset_right)
  have hupp := card_le_card hsub
  have h₀ : P.Nonempty := card_pos.mp (by omega)
  have hun := ZMod.cauchy_davenport hp h₀
    (show (U ∪ V).Nonempty from card_pos.mp (by omega))
  have hin := ZMod.cauchy_davenport hp h₀
    (show (U ∩ V).Nonempty from card_pos.mp (by omega))
  have hmin := h.2 (U ∩ V) ⟨ha, h₂, by omega, by omega⟩
  omega

private theorem atom_thin (hp : p.Prime) (h : Atom P Q) : Thin Q := by
  intro u v hne
  have ⟨ha, hb, he, hc⟩ := h.1
  have hsize (z : ZMod p) : (P + shifted Q z).card = (P + Q).card := by
    rw [shifted_singleton, ← add_assoc, card_add_singleton]
  apply atom_intersection hp h (shifted_card Q u) (shifted_card Q v) (hsize u) (hsize v)
  have hcd := ZMod.cauchy_davenport hp (show Q.Nonempty from card_pos.mp (by omega))
    (show ({u, v} : Finset (ZMod p)).Nonempty from ⟨u, by simp⟩)
  rw [card_pair hne, shifted_pair] at hcd
  omega

private theorem thin_size (h : Critical P Q) (hthin : Thin P) : P.card ≤ Q.card := by
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp h.2.1
  have hun : shifted P u ∪ shifted P v ⊆ P + Q :=
    union_subset (shifted_subset_add hu) (shifted_subset_add hv)
  have hcard := card_union_add_card_inter (shifted P u) (shifted P v)
  rw [shifted_card, shifted_card] at hcard
  have hh := hthin u v huv
  have hle := card_le_card hun
  have he := h.2.2.1
  omega

private theorem two_thin (h : Critical P Q) (ht : Thin P) (ht' : Thin Q) :
    P.card = 2 := by
  have h₁ := thin_size h ht
  have h₂ := thin_size h.symm ht'
  have ⟨ha, hb, he, _⟩ := h
  by_contra hbad
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hb
  have hun : shifted P u ∪ shifted P v ⊆ P + Q :=
    union_subset (shifted_subset_add hu) (shifted_subset_add hv)
  have hcard := card_union_add_card_inter (shifted P u) (shifted P v)
  rw [shifted_card, shifted_card] at hcard
  have hh := ht u v huv
  have heq : shifted P u ∪ shifted P v = P + Q :=
    eq_of_subset_of_card_le hun (by omega)
  have hex : ((Q.erase u).erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu]
    omega
  obtain ⟨w, hw⟩ := hex
  obtain ⟨hwv, hw⟩ := mem_erase.mp hw
  obtain ⟨hwu, hw⟩ := mem_erase.mp hw
  have hs : shifted P w ⊆ shifted P u ∪ shifted P v := heq.symm ▸ shifted_subset_add hw
  have hinc : shifted P w ⊆ (shifted P w ∩ shifted P u) ∪ (shifted P w ∩ shifted P v) := by
    intro z hz
    exact mem_union.mpr ((mem_union.mp (hs hz)).imp
      (fun hu => mem_inter.mpr ⟨hz, hu⟩) (fun hv => mem_inter.mpr ⟨hz, hv⟩))
  have hle := (card_le_card hinc).trans (card_union_le _ _)
  rw [shifted_card] at hle
  have h₃ := ht w u hwu
  have h₄ := ht w v hwv
  omega

/--
The required implication of Vosper’s theorem. A two-element critical partner gives the desired
step d as the difference of its elements.
-/
theorem run_of_critical (hp : p.Prime) (h : Critical P Q) : ∃ d, OneRun P d := by
  obtain ⟨U, hu⟩ := atom_exists h
  obtain ⟨V, hv⟩ := atom_exists hu.1.symm
  have htwo := two_thin hv.1 (atom_thin hp hu) (atom_thin hp hv)
  obtain ⟨u, hum, v, hvm, hne⟩ := one_lt_card.mp hu.1.2.1
  have hinc : shifted P u ∪ shifted P v ⊆ P + U :=
    union_subset (shifted_subset_add hum) (shifted_subset_add hvm)
  have hle := card_le_card hinc
  have hcard := card_union_add_card_inter (shifted P u) (shifted P v)
  have hdiff := card_sdiff_add_card_inter (shifted P u) (shifted P v)
  rw [shifted_card, shifted_card] at hcard
  rw [shifted_card] at hdiff
  have hcrit := hu.1.2.2.1
  refine ⟨u - v, sub_ne_zero.mpr hne, ?_⟩
  have hadd := shift_pair P 0 u v
  have hzero : shifted P 0 = P := by simp [shifted]
  rw [zero_add, hzero, ← sub_eq_add_neg] at hadd
  unfold loss
  omega

/--
The classical lower bound improves by one if one side is not a progression. The
complementary-set exception requires the cap at p−1.
-/
theorem vosper_bound (hp : p.Prime) (ha : 2 ≤ P.card) (hb : 2 ≤ Q.card)
    (hnot : ∀ d, ¬ OneRun P d) :
    min (p - 1) (P.card + Q.card) ≤ (P + Q).card := by
  by_contra! hsmall
  have hcd := ZMod.cauchy_davenport hp
    (show P.Nonempty from card_pos.mp (by omega)) (show Q.Nonempty from card_pos.mp (by omega))
  obtain ⟨d, hd⟩ := run_of_critical hp (show Critical P Q from ⟨ha, hb, by omega, by omega⟩)
  exact hnot d hd

end Ouyang
