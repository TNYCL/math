module

public import Ouyang.HighPair

/-!
Bir yönün ortak satırlarında en çok iki isabet görülür. Ortak olmayan
satırların da yeni kesişim ortalamasına getirdiği sınırlamayı kullanıyoruz.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p s b c q k u t l h : ℕ} [NeZero p] {X Y B V : Finset (ZMod p)} {d : ZMod p}

def TwoPossible (p x y m v u c : ℕ) : Prop :=
  ∃ w, c ≤ w ∧ w ≤ x ∧ x*y ≤ m*2+v*(u+1)+(p-m-v)*w ∧
    x*2+(x+y+m)*(w*(x+2))+2*((y-x)*(x-w)) ≤
      p*(w*(x+2))+5*(x*w)+m*(2*(w+x))

theorem two_possible (hp : p.Prime) (hv : V.Nonempty) (hx : V.card ≤ X.card)
    (hy : X.card ≤ Y.card) (h : ∀ b ∈ V, hits X Y b ≤ 2)
    (he : p+4 ≤ X.card+Y.card+V.card) (hsize : 9 ≤ X.card)
    (hu : 1 ≤ u) (ht : V.card+t ≤ crossSize X Y (u+1))
    (hc : ∃ z, c ≤ hits X Y z) :
    TwoPossible p X.card Y.card V.card t u c := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (hits X Y) univ_nonempty
  let w := hits X Y z
  have hmax (a) : hits X Y a ≤ w := hz _ (mem_univ _)
  have hw : w ≤ X.card := hits_le _ _ _
  have h₀ := max_hits_bound h hmax
  have hpos : 2 < w := by
    by_contra! hbad
    have hlow := Nat.mul_le_mul_right Y.card hsize
    have hhigh := Nat.mul_le_mul_left p hbad
    omega
  have hnone : (atLeast X Y (w+1)).card ≤ 0 := by
    apply le_of_eq
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun a ha => (Nat.not_succ_le_self _) ((mem_atLeast.mp ha).trans (hmax a))
  have hr : crossSize X Y (u+1) ≤ p := by
    have := cross_partition X Y (u+1);omega
  have hh := split_sum h (by omega : 2 ≤ u+1) ht (le_refl w) hmax hnone (by omega)
  obtain ⟨a,ha⟩ := hc
  refine ⟨w,ha.trans (hmax a),hw,by simpa using hh,?_⟩
  let L := Y.card+2-w
  have hl : L+w=Y.card+2 := by unfold L;omega
  have hm := moment_upper hp hv h hpos ⟨z,rfl⟩ hl
  have ha := weight_sum 2 hmax hw
  have hb := weight_on_rows h hpos.le
  rw [← sum_add_sum_compl V (fun v => weight 2 w X.card (hits X Y v))] at ha
  simpa only [zero_add] using precise_numeric (p := p) (n := V.card) (v := 0) hy hw hl
    (by omega)

theorem reverse_cross (X Y : Finset (ZMod p)) (i : ℕ) :
    crossSize Y X i = crossSize X Y i := by
  have hset : below (hits Y X) i = -(below (hits X Y) i) := by
    ext a
    rw [mem_below,mem_neg]
    constructor
    · intro h
      exact ⟨-a,mem_below.mpr (by rw [hits_reverse];exact h),neg_neg _⟩
    rintro ⟨u,hu,rfl⟩
    rw [hits_reverse]
    exact mem_below.mp hu
  rw [crossSize,hset,card_neg,crossSize]

theorem two_unordered (hp : p.Prime) (hv : V.Nonempty) (hx : V.card ≤ X.card)
    (hy : V.card ≤ Y.card) (h : ∀ b ∈ V, hits X Y b ≤ 2)
    (he : p+4 ≤ X.card+Y.card+V.card) (hx' : 9 ≤ X.card) (hy' : 9 ≤ Y.card)
    (hu : 1 ≤ u) (ht : V.card+t ≤ crossSize X Y (u+1))
    (hc : ∃ z, c ≤ hits X Y z) :
    TwoPossible p (min X.card Y.card) (max X.card Y.card) V.card t u c := by
  rcases le_total X.card Y.card with hor|hor
  · rw [min_eq_left hor,max_eq_right hor]
    exact two_possible hp hv hx hor h he hx' hu ht hc
  rw [min_eq_right hor,max_eq_left hor,← card_neg V]
  have hrev : ∀ b ∈ -V, hits Y X b ≤ 2 := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_neg.mp hb
    rw [hits_reverse];exact h a ha
  obtain ⟨z,hz⟩ := hc
  exact two_possible hp hv.neg (by rw [card_neg];omega) hor hrev (by rw [card_neg];omega)
    hy' hu (by rw [card_neg,reverse_cross];omega) ⟨-z,by rw [hits_reverse];exact hz⟩

omit [NeZero p] in
theorem hits_enlarge (X Y U : Finset (ZMod p)) (z : ZMod p) :
    hits U Y z ≤ hits X Y z + (U \ X).card := by
  let T := U.filter fun a => a+z ∈ Y
  have hsub : T ⊆ (X.filter fun a => a+z ∈ Y) ∪ (U \ X) := by
    intro a ha
    obtain ⟨hu,hy⟩ := mem_filter.mp ha
    by_cases hh : a ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,hy⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hu,hh⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem shifted_two (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (hy : B.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4) (hav : Avoids X B Y)
    (hlo : l ≤ loss B B d) (hhi : loss B B d ≤ h) (hlen : h < B.card)
    (hu : h < loss X X d) (hc : ∃ z, c ≤ hits X Y z) :
    TwoPossible p (min (X.card+loss X X d) Y.card) (max (X.card+loss X X d) Y.card)
      (B.card-h) (h+l) (loss X X d) c := by
  let C := B.filter fun b => b+d ∈ B
  let U := shifted X d ∪ X
  have hC : C.card+loss B B d=B.card := hits_loss B B d
  have hU : loss X X d+X.card=U.card := card_sdiff_add_card _ _
  obtain ⟨V,hV,hv⟩ := exists_subset_card_eq (s := C) (show B.card-h ≤ C.card by omega)
  have hpairs (b) (hb : b ∈ V) : hits U Y b ≤ 2 := by
    obtain ⟨hb,hbd⟩ := mem_filter.mp (hV hb)
    have h₁ : hits X Y b ≤ 1 := hav b hb
    have h₂ : hits X Y (b+d) ≤ 1 := hav _ hbd
    have he : shifted U b = shifted X (b+d) ∪ shifted X b := by
      unfold U
      rw [shifted_singleton,union_add,shifted_singleton X d,add_assoc,
        singleton_add_singleton,add_comm d b,shifted_singleton,shifted_singleton]
    rw [hits_inter,he,union_inter_distrib_right]
    rw [hits_inter] at h₁ h₂
    exact (card_union_le _ _).trans (by omega)
  have hmid : V.card+(h+l) ≤ crossSize U Y (loss X X d+1) := by
    have hrev : (U \ shifted X d).card = loss X X d := by
      have hh := card_sdiff_add_card U (shifted X d)
      rw [union_eq_left.mpr (show shifted X d ⊆ U from subset_union_left),shifted_card] at hh
      omega
    have hs : shifted B (-d) ∪ B ⊆ below (hits U Y) (loss X X d+1) := by
      intro b hb
      rw [mem_below]
      rcases mem_union.mp hb with hb|hb
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
        have hh : hits (shifted X d) Y (v + -d) = hits X Y v := by
          rw [hits_inter,hits_inter X,shifted_singleton,shifted_singleton X d,add_assoc,
            singleton_add_singleton,show d+(v + -d)=v by abel,shifted_singleton]
        have ht := hits_enlarge (shifted X d) Y U (v+ -d)
        rw [hh,hrev] at ht
        have : hits X Y v ≤ 1 := hav v hv
        omega
      have ht := hits_enlarge X Y U b
      have hdiff : (U \ X).card = loss X X d := by
        rw [show U = shifted X d ∪ X from rfl,union_sdiff_right]
        rfl
      have : hits X Y b ≤ 1 := hav b hb
      omega
    have hg := card_le_card hs
    rw [← card_sdiff_add_card,← loss,loss_self_neg] at hg
    unfold crossSize;omega
  have hpeak : ∃ z, c ≤ hits U Y z := by
    obtain ⟨z,hz⟩ := hc
    exact ⟨z,hz.trans (card_le_card (filter_subset_filter _ subset_union_right))⟩
  have hh := two_unordered hp (card_pos.mp (by omega)) (by omega) (by omega)
    hpairs (by omega) (by omega) (by omega) (by omega) hmid hpeak
  rwa [hv,← hU,Nat.add_comm (loss X X d)] at hh

end Ouyang
