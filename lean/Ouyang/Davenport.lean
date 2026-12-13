module

public import Ouyang.Triple

/-!
The Davenport transform of Hamidoune and Rødseth gives stronger growth for auxiliary sets of
size at least three in a putative obstruction.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T Q : Finset (ZMod p)} {u z : ZMod p}

/-- The size of the sumset is at most the sum of the two cardinalities. -/
def Narrow (B Q : Finset (ZMod p)) : Prop :=
  3 ≤ Q.card ∧ (B+Q).card ≤ B.card + Q.card ∧ (B+Q).card + 4 ≤ p

def MinimalNarrow (B Q : Finset (ZMod p)) : Prop :=
  Narrow B Q ∧ ∀ V, Narrow B V → Q.card ≤ V.card

private theorem minimal_narrow (h : Narrow B Q) : ∃ V, MinimalNarrow B V := by
  classical
  have hex : ∃ n, ∃ V, Narrow B V ∧ V.card = n := ⟨_,Q,h,rfl⟩
  obtain ⟨V,hv,he⟩ := Nat.find_spec hex
  exact ⟨V,hv,fun U hu => he ▸ Nat.find_min' hex ⟨U,hu,rfl⟩⟩

/-- Keep b when z-b is outside the old sumset. -/
def keep (B Q : Finset (ZMod p)) (z : ZMod p) := Q.filter fun b => z-b ∉ B+Q

theorem keep_subset (B Q : Finset (ZMod p)) (z) : keep B Q z ⊆ Q := filter_subset _ _

theorem keep_disjoint (B Q : Finset (ZMod p)) (z) {v} (hv : v ∈ Q) :
    z - v ∉ B + keep B Q z := by
  intro h
  obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp h
  apply (mem_filter.mp hb).2
  exact mem_add.mpr ⟨a,ha,v,hv,by rw [show z = a+b+v from (eq_sub_iff_add_eq.mp he).symm]; abel⟩

theorem keep_growth (B Q : Finset (ZMod p)) (z) :
    (B + keep B Q z).card + (Q \ keep B Q z).card ≤ (B+Q).card := by
  let W := Q \ keep B Q z
  let F := W.image fun v => z-v
  have hs : F ⊆ B+Q := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    by_contra h
    exact hv' (mem_filter.mpr ⟨hv,h⟩)
  have hdis : Disjoint (B + keep B Q z) F := by
    rw [disjoint_left]
    intro d hd hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact keep_disjoint B Q z (mem_sdiff.mp hv).1 hd
  have hle := card_le_card (union_subset (Finset.add_subset_add_left (s := B)
    (keep_subset B Q z)) hs)
  have hF : F.card = W.card := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  rw [card_union_of_disjoint hdis, hF] at hle
  exact hle

/--
A nonempty proper transform of a smallest auxiliary set has at most two elements. Two elements
give a direction of small loss.
-/
theorem keep_pair (h : MinimalNarrow B Q) (hz : z ∈ B+Q+Q) (hu : u ∈ keep B Q z)
    {v} (hv : v ∈ keep B Q z) : loss B B (v-u) ≤ 2 := by
  have hsub := keep_subset B Q z
  have hle := keep_growth B Q z
  have hg := card_sdiff_add_card_eq_card hsub
  have h₁ := card_le_card (Finset.add_subset_add_left (s := B) hsub)
  obtain ⟨_,hs,hcap⟩ := h.1
  have hsize : (keep B Q z).card ≤ 2 := by
    by_contra! h₃
    have hm := h.2 (keep B Q z) ⟨h₃,by omega,by omega⟩
    have he := eq_of_subset_of_card_le hsub hm
    obtain ⟨d,hd,b,hb,rfl⟩ := mem_add.mp hz
    have hbm : b ∈ keep B Q (d+b) := by rwa [he]
    exact (mem_filter.mp hbm).2 (by simpa)
  have hp : ({v,u} : Finset (ZMod p)) ⊆ keep B Q z := by
    intro b hb
    rcases mem_insert.mp hb with rfl|he
    · exact hv
    · rwa [mem_singleton.mp he]
  have h₂ := card_le_card (Finset.add_subset_add_left (s := B) hp)
  rw [card_pair_growth] at h₂
  omega

/-- Neighbouring differences may have either sign. Include the zero difference as well. -/
def near (B Q : Finset (ZMod p)) (u : ZMod p) :=
  Q.filter fun v => loss B B (v-u) ≤ 2

theorem near_lower (hp : p.Prime) (ho : Obstruction A B T) (hn : 8 ≤ B.card)
    (h : MinimalNarrow B Q) (hu : u ∈ Q) : min 3 (Q.card - 1) ≤ (near B Q u).card := by
  let D := B+Q
  let X := (D+Q) \ shifted D u
  let V := Q \ near B Q u
  have ⟨hq,hsmall,hcap⟩ := h.1
  have hne : Q.Nonempty := ⟨u,hu⟩
  have hdn : D.Nonempty := ho.2.1.add hne
  have hd : D.card ≤ B.card + Q.card := hsmall
  have hd' : D.card + 4 ≤ p := hcap
  have hn' : 3 * B.card ≤ p := by
    have := ho.2.2.1
    have := ho.2.2.2.1
    omega
  have hx : min 4 Q.card ≤ X.card := by
    have hsum : D.card + X.card = (D+Q).card := by
      have hs := card_sdiff_add_card_eq_card (shifted_subset_add (P := D) hu)
      rw [shifted_card, add_comm] at hs
      exact hs
    by_contra! hlt
    have hcd := ZMod.cauchy_davenport hp hdn hne
    have hD : 2 ≤ D.card := by
      have hg := ZMod.cauchy_davenport hp ho.2.1 hne
      have hb := ho.2.1.card_pos
      change _ ≤ D.card at hg
      omega
    have hc : Critical D Q := ⟨hD,by omega,by omega,by omega⟩
    obtain ⟨d,hr⟩ := run_of_critical hp hc.symm
    exact no_progression_partner hp ho hq hsmall (by omega) hr
  have hsub : X + (-V) ⊆ D \ shifted B u := by
    intro d hd
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hd
    obtain ⟨v,hv,rfl⟩ := mem_neg.mp hb
    obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    have hu' : u ∈ keep B Q a := mem_filter.mpr ⟨hu,fun h₀ =>
      ha' (mem_image.mpr ⟨a-u,h₀,sub_add_cancel _ _⟩)⟩
    rw [← sub_eq_add_neg]
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · by_contra h₀
      exact hv' (mem_filter.mpr ⟨hv,keep_pair h ha hu' (mem_filter.mpr ⟨hv,h₀⟩)⟩)
    · exact fun hm => keep_disjoint B Q a hv (shifted_subset_add hu' hm)
  have hv : V.card + (near B Q u).card = Q.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  by_cases hz : V.card = 0
  · omega
  have hL := (ZMod.cauchy_davenport hp (show X.Nonempty from card_pos.mp (by omega))
    (show V.Nonempty from card_pos.mp (by omega)).neg).trans (card_le_card hsub)
  rw [card_neg, card_sdiff_of_subset (shifted_subset_add (P := B) hu), shifted_card] at hL
  omega

private theorem another (hp : p.Prime) (ho : Obstruction A B T) (hn : 8 ≤ B.card)
    (h : MinimalNarrow B Q) (hu : u ∈ Q) :
    ∃ v ∈ Q, v ≠ u ∧ loss B B (v-u) ≤ 2 := by
  have hlow := near_lower hp ho hn h hu
  have hq := h.1.1
  have hle : ¬ near B Q u ⊆ {u} := by
    intro h
    have := card_le_card h
    rw [card_singleton] at this
    omega
  obtain ⟨v,hv,hne⟩ := not_subset.mp hle
  exact ⟨v,(mem_filter.mp hv).1,fun he => hne (mem_singleton.mpr he),(mem_filter.mp hv).2⟩

private theorem boundary (hp : p.Prime) (hQ : Q.Nonempty) (hsmall : Q.card < p)
    {d : ZMod p} (hd : d ≠ 0) : ∃ u ∈ Q, u-d ∉ Q := by
  by_contra! h
  have hsub : Q + ({0,-d} : Finset (ZMod p)) ⊆ Q := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    rcases mem_insert.mp hb with rfl|he
    · simpa
    · rw [mem_singleton.mp he, ← sub_eq_add_neg]
      exact h a ha
  have hcd := (ZMod.cauchy_davenport hp hQ (insert_nonempty _ _)).trans (card_le_card hsub)
  rw [card_pair (Ne.symm (neg_ne_zero.mpr hd))] at hcd
  omega

/--
A smallest partner with small sumset must have three elements. Confining the two neighbouring
differences to one direction rules out this case as well.
-/
theorem no_narrow_partner (hp : p.Prime) (ho : Obstruction A B T) (hn : 8 ≤ B.card)
    (hbad : Narrow B Q) : False := by
  obtain ⟨V,h⟩ := minimal_narrow hbad
  have ⟨hv,hs,hcap⟩ := h.1
  have hne : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hne
  have hne : V.Nonempty := ⟨a,ha⟩
  obtain ⟨b,_,hba,hsmall⟩ := another hp ho hn h ha
  let d := b-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hba
  have hstep (x y) (hne : y ≠ x) (hy : loss B B (y-x) ≤ 2) : y = x+d ∨ y = x-d := by
    rcases unique_two_direction hp ho hn hd (sub_ne_zero.mpr hne) hsmall hy with he|he
    · exact .inl (by rw [← he]; abel)
    · exact .inr (by rw [sub_eq_add_neg, ← he]; abel)
  have hlen : V.card < p := by
    have hcd := ZMod.cauchy_davenport hp ho.2.1 hne
    omega
  obtain ⟨u,hu,hprev⟩ := boundary hp hne hlen hd
  have hpair : near B V u ⊆ {u,u+d} := by
    intro v hv'
    obtain ⟨hv',hle⟩ := mem_filter.mp hv'
    by_cases he : v = u
    · exact mem_insert.mpr (.inl he)
    rcases hstep u v he hle with e|e
    · exact mem_insert.mpr (.inr (mem_singleton.mpr e))
    · exact (hprev (e ▸ hv')).elim
  have h₁ := near_lower hp ho hn h hu
  have h₂ := card_le_card hpair
  have h₃ := card_insert_le u ({u+d} : Finset (ZMod p))
  rw [card_singleton] at h₃
  have hv3 : V.card = 3 := by omega
  obtain ⟨v,hvm,hvu,hv'⟩ := another hp ho hn h hu
  have hvpos : v = u+d := (hstep u v hvu hv').resolve_right (fun e => hprev (e ▸ hvm))
  have hnsub : ¬ V ⊆ {u,v} := by
    intro hv'
    have := card_le_card hv'
    rw [card_pair hvu.symm] at this
    omega
  obtain ⟨t,ht,ht'⟩ := not_subset.mp hnsub
  simp only [mem_insert,mem_singleton,not_or] at ht'
  obtain ⟨r,hr,hrt,hsmall'⟩ := another hp ho hn h ht
  have hex : V = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hu, hvm, ht]
    · rw [card_insert_of_notMem (by simp [hvu.symm, Ne.symm ht'.1]), card_pair (Ne.symm ht'.2)]
      omega
  rw [hex] at hr
  simp only [mem_insert, mem_singleton] at hr
  have hvnext : t = v+d := by
    rcases hr with e|e|e <;> subst r
    · rcases hstep t u hrt hsmall' with e|e
      · exact (hprev (by rw [e, add_sub_cancel_right]; exact ht)).elim
      · exact (ht'.2 (by rw [hvpos, e, sub_add_cancel])).elim
    · rcases hstep t v hrt hsmall' with e|e
      · exact (ht'.1 (add_right_cancel (e.symm.trans hvpos))).elim
      · rw [e, sub_add_cancel]
    · exact (hrt rfl).elim
  have hinc : ({0,d,-d} : Finset (ZMod p)) + {v} ⊆ V := by
    intro z hz
    obtain ⟨q,hq,r,hr,rfl⟩ := mem_add.mp hz
    rw [mem_singleton.mp hr]
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl|rfl|he
    · simpa
    · rwa [add_comm, ← hvnext]
    · rwa [he, hvpos, show -d + (u+d) = u by abel]
  have hle := card_le_card (Finset.add_subset_add_left (s := B) hinc)
  rw [← add_assoc, card_add_singleton] at hle
  have htr := triple_growth hp ho hd hsmall
  omega

/-- The form of the Hamidoune–Rødseth growth bound needed for putative obstructions. -/
theorem strong_growth (hp : p.Prime) (ho : Obstruction A B T) (hn : 8 ≤ B.card)
    (hq : 3 ≤ Q.card) : min (p-3) (B.card + Q.card + 1) ≤ (B+Q).card := by
  by_contra! h
  exact no_narrow_partner hp ho hn (Q := Q) ⟨hq,by omega,by omega⟩

end Ouyang
