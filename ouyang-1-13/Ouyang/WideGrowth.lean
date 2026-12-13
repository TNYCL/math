module

public import Ouyang.IntegerHoles

/-! Dört veya daha çok öteleme için güçlendirilmiş büyüme sınırı. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p M L : ℕ} {A B Q T : Finset (ZMod p)} {u v d : ZMod p}

theorem enclose_of_gap (hp : p.Prime) (hd : d ≠ 0) (hb : B.Nonempty)
    (hgap : ∃ a : ZMod p, ∀ i < L, term a (-d) i ∉ B) :
    ∃ v M, Enclosed B v d M ∧ M+L < p := by
  obtain ⟨a,ha⟩ := hgap
  let z := a+d
  have lift (b) (hb : b ∈ B) : ∃ i : ℕ, i+L < p ∧ term z d i = b := by
    obtain ⟨i,hi,he⟩ := term_index hp hd z b
    refine ⟨i,?_,he⟩
    by_contra! h
    apply ha (p-(i+1)) (by omega)
    have heq : term a (-d) (p-(i+1)) = term z d i := by
      have hj : ((↑(p-(i+1) : ℕ) : ZMod p)+i+1) = 0 := by
        rw [← Nat.cast_add,← Nat.cast_succ,show (p-(i+1)+i).succ=p by omega]
        simp
      rw [term,term,mul_neg,show (↑(p-(i+1) : ℕ) : ZMod p) = -(i : ZMod p)-1 by
        calc
          _ = (↑(p-(i+1) : ℕ) : ZMod p)+i+1-i-1 := by abel
          _ = _ := by rw [hj];abel]
      unfold z;ring
    rwa [heq,he]
  choose! f hf he using lift
  obtain ⟨b,hb',hmin⟩ := exists_min_image B f hb
  obtain ⟨c,hc,hmax⟩ := exists_max_image B f hb
  have hidx (x) (hx : x ∈ B) : term b d (f x-f b) = x := by
    calc
      _ = term (term z d (f b)) d (f x-f b) := by rw [he _ hb']
      _ = x := by rw [term_shift,Nat.add_sub_of_le (hmin _ hx),he _ hx]
  refine ⟨b,f c-f b,⟨hd,hb',by rw [hidx _ hc];exact hc,?_⟩,by have := hf _ hc;omega⟩
  intro x hx
  exact ⟨_,Nat.sub_le_sub_right (hmax _ hx) _,hidx x hx⟩

def termSet (B : Finset (ZMod p)) (v d : ZMod p) (M : ℕ) :=
  (range (M+1)).filter fun i => term v d i ∈ B

theorem Enclosed.indices (hp : p.Prime) (h : Enclosed B v d M) (hm : M < p) :
    0 ∈ termSet B v d M ∧ M ∈ termSet B v d M ∧ (termSet B v d M).card = B.card := by
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [term_start];exact h.2.1⟩,
    mem_filter.mpr ⟨mem_range.mpr (by omega),h.2.2.1⟩,?_⟩
  apply card_bij (fun i _ => term v d i)
  · exact fun _ hi => (mem_filter.mp hi).2
  · intro i hi j hj he
    have := mem_range.mp (mem_filter.mp hi).1
    have := mem_range.mp (mem_filter.mp hj).1
    exact term_inj hp h.1 (by omega) (by omega) he
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := h.2.2.2 _ hb
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hb⟩,rfl⟩

theorem index_sum (hp : p.Prime) (hd : d ≠ 0) (hml : M+L < p) :
    (termSet B v d M + termSet Q u d L).card ≤ (B+Q).card := by
  have describe {z : ℕ} (hz : z ∈ termSet B v d M + termSet Q u d L) :
      z < p ∧ term (v+u) d z ∈ B+Q := by
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hz
    obtain ⟨hi,hib⟩ := mem_filter.mp hi
    obtain ⟨hj,hjq⟩ := mem_filter.mp hj
    refine ⟨by have := mem_range.mp hi;have := mem_range.mp hj;omega,
      mem_add.mpr ⟨_,hib,_,hjq,?_⟩⟩
    simp only [term,Nat.cast_add,add_mul]
    abel
  apply card_le_card_of_injOn (term (v+u) d)
  · exact fun _ hz => (describe hz).2
  · exact fun _ hi _ hj he => term_inj hp hd (describe hi).1 (describe hj).1 he

theorem near_run_of_atom (hp : p.Prime) (hb : B.Nonempty)
    (hq : Enclosed Q u d L) (hl : L < p) (hq4 : Q.card=4)
    (hsmall : (B+Q).card ≤ B.card+5)
    (hcore : ∃ a, ∀ i < L, term a d i ∈ B)
    (hgap : ∃ a, ∀ i < L, term a (-d) i ∉ B) :
    ∃ v M, Within B v d M 2 := by
  obtain ⟨v,M,hb',hml⟩ := enclose_of_gap hp hq.1 hb hgap
  obtain ⟨hu₀,huM,hu⟩ := hb'.indices hp (by omega)
  obtain ⟨hv₀,hvL,hv⟩ := hq.indices hp hl
  have hs := index_sum (v := v) (u := u) (Q := Q) (B := B) hp hq.1 hml
  have hpos : 0 < L := by
    have h := card_filter_le (range (L+1)) (fun i => term u d i ∈ Q)
    rw [card_range] at h
    unfold termSet at hv
    omega
  obtain ⟨a,ha⟩ := hcore
  obtain ⟨j,hj,hja⟩ := hb'.2.2.2 a (by simpa [term_start] using ha 0 hpos)
  have hblock (i) (hi : j ≤ i) (hi' : i < j+L) : i ∈ termSet B v d M := by
    have hm : term v d i ∈ B := by
      have h₀ := ha (i-j) (by omega)
      rwa [← hja,term_shift,Nat.add_sub_of_le hi] at h₀
    obtain ⟨k,hk,hki⟩ := hb'.2.2.2 _ hm
    have := term_inj hp hq.1 (by omega) (by omega) hki
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩
  have ht := few_integer_holes hu₀ huM (filter_subset _ _) hv₀ hvL (filter_subset _ _)
    hblock (by omega) (by omega)
  exact ⟨v,M,hq.1,hb'.2.1,by omega,by omega,hb'.2.2.2⟩

theorem wide_growth (hp : p.Prime) (ho : Obstruction A B T) (hn : 65 ≤ B.card)
    (hq : 4 ≤ Q.card) : min (p-3) (B.card+Q.card+2) ≤ (B+Q).card := by
  by_contra! h
  obtain ⟨V,hv,hmin⟩ := small_four_partner
    (show FourPartner B Q from ⟨hq,by omega,by omega⟩)
  obtain ⟨hs,u,d,L,hen,hl,hcore,hgap⟩ := four_atom_block hp ho hn hv hmin
  obtain ⟨v,M,hw⟩ := near_run_of_atom hp ho.2.1 hen hl hs
    (by have := hv.2.1;omega) hcore hgap
  have := few_holes_bound hp ho hw
  omega

end Ouyang
