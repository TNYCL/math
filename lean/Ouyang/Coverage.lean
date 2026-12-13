module

public import Ouyang.TableScan
public import Ouyang.Square
public import Ouyang.Linear

/-!
The scan cannot miss a genuine obstruction. Order the interchangeable sides with the smaller
first. The value of b can be chosen afresh in each interval.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p k q : ℕ} {A B T X Y : Finset (ZMod p)} {us : List Bundle}

theorem profile_of_gain [NeZero p] (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (hy : X.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hg : Expansion B q k) (hq : q ≤ 3) (hk : k < B.card) (hr : B.card+2+k+q ≤ p) :
    ∃ s b c, Profile X B Y s b c q k := by
  obtain ⟨dx,hdx,_,hminx⟩ := least_loss X (by omega)
  obtain ⟨dy,hdy,_,hminy⟩ := least_loss Y (by omega)
  obtain ⟨a,_,ha⟩ := exists_max_image univ (hits X Y) univ_nonempty
  obtain ⟨b,hb,hb'⟩ := find_top X Y (by omega : q < p)
  refine ⟨min (loss X X dx) (loss Y Y dy),b,hits X Y a,hp,hn,hx,hy,he,h,hq,hr,hg,
    ?_,?_,⟨a,rfl⟩,fun z => ha _ (mem_univ z),hb,hb'⟩
  · rcases le_total (loss X X dx) (loss Y Y dy) with h₁|h₁
    · exact ⟨dx,hdx,Or.inl (le_min le_rfl h₁)⟩
    exact ⟨dy,hdy,Or.inr (le_min h₁ le_rfl)⟩
  exact fun d hd => ⟨(min_le_left _ _).trans (hminx d hd),(min_le_right _ _).trans (hminy d hd)⟩

theorem clear_size [NeZero p] (hp : p.Prime) (ho : Obstruction A B T) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4)
    (h : Avoids X B Y) (hr : Registry us) (ht : scanSize us p B.card X.card) : False := by
  obtain ⟨d,hd,hl,hmin⟩ := least_loss B (by omega)
  have h₂ : 2 ≤ loss B B d := by
    by_contra! hh
    exact no_run_obstruction hp ho (Or.inr ⟨hd,by omega⟩)
  have hu := (ninety_six_obstruction hp ho).2
  obtain ⟨a,ha,ha₂,hlo,hhi⟩ := bands_cover h₂ (by omega)
  rw [scanSize] at ht
  rcases Bool.or_eq_true_iff.mp ht with hbad|hscan
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hbad
    exact hbad.2.not_ge (quadratic_side hp ho hn hx hy he h hbad.1)
  have hv := List.all_eq_true.mp hscan a ha
  simp only [scanBand,Bool.or_eq_true,decide_eq_true_eq] at hv
  have hv' := hv.resolve_left (by omega)
  let k := gainFor p B.card a.1
  have hk : k ≤ a.1 := chosen_le _ _ ha₂
  have ⟨hq,hq'⟩ := depth_range k
  have hg : Expansion B (depthFor k) k :=
    chosen_growth hp ho hn (fun u hu => hlo.trans (hmin u hu))
  have hb := ho.2.2.1
  have hc := ho.2.2.2.1
  obtain ⟨s,b,c,hprof⟩ := profile_of_gain hp hn hx hy he h hg hq' (by omega) (by omega)
  rw [show p+4-B.card-X.card=Y.card by omega] at hv'
  exact hprof.clear_group hr hq hd hl hlo hhi hv'

def Eliminated (p : ℕ) : Prop :=
  p.Prime → ∀ A B T : Finset (ZMod p), Obstruction A B T → False

theorem clear_prime (hr : Registry us) (ht : scanPrime us p) : Eliminated p := by
  intro hp A B T ho
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hn,hx,hmax⟩ := ninety_six_obstruction hp ho
  have hs := square_obstruction hp ho
  have hl := linear_obstruction hp (by omega) ho
  have ⟨_,_,hm,hcap,he,h⟩ := ho
  have ht' := throughout_apply ht hn (by omega)
  have hi : min A.card T.card ≤ upperSide p B.card := by
    unfold upperSide
    omega
  have hv := throughout_apply ht' hx hi
  rcases le_total A.card T.card with h₁|h₁
  · rw [min_eq_left h₁] at hv
    exact clear_size hp ho hn hm h₁ (by omega) h hr hv
  rw [min_eq_right h₁] at hv
  exact clear_size hp ho hn (by rw [card_neg];omega)
    (by rw [card_neg,card_neg];omega) (by rw [card_neg,card_neg];omega)
    (avoids_dual h) hr (by rw [card_neg];exact hv)

end Ouyang
