module

public import Ouyang.Score

/-! Sayısal sınırlar için Lean çekirdeğinin kontrol ettiği tamsayı karşılaştırmaları. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {x y p n m s k t c b q w : ℕ} {A B T X Y : Finset (ZMod p)} {d : ZMod p}

def highFloor (x y m : ℕ) := (x*y-m-3*x-1)/(x+y-7)+1

def checkCost (x y m s k t : ℕ) : Bool :=
  let b := highFloor x y m
  decide (1 < b ∧ b ≤ x ∧ m + 3*x + (x+y)*(b-1) < x*y + 7*(b-1) ∧
    m*x < charge x b s k t b + (x-m)*b+(y-x)*(x-b) ∧
    m*x < charge x b s k t x + (x-m)*x)

def trial (x m s k t : ℕ) : Bool := checkCost x (max x (261-x-m)) m s k t

def allTrials (x : ℕ) : Bool :=
  trial x (min 64 x) (if x ≤ 64 then 7 else 9) 2 x &&
  (decide (x < 65) || trial x x 9 2 12) &&
  trial x x 10 3 x &&
  trial x x (min (x/2) 15) 4 x &&
  trial x x (min (x/2) 18) 5 x &&
  trial x x (min (x/2) 24) 8 x &&
  trial x x (min (x/2) 29) 14 x &&
  trial x x (min (x/2) 35) 19 x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem all_trials (hl : 22 ≤ x) (hu : x ≤ 96) : allTrials x := by
  have h : (List.range' 22 75).all allTrials = true := by decide +kernel
  apply List.all_eq_true.mp h
  rw [List.mem_range']
  exact ⟨x-22,by omega,by omega⟩

theorem cost_conflict [NeZero p] (h : Avoids X B Y) (hy : y ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (hn : B.card ≤ m)
    (hc : checkCost X.card y m s k t)
    (hcharge : ∀ b, 1 < b → 4 ≤ (atLeast X Y b).card →
      ∃ c, b ≤ c ∧ c ≤ X.card ∧
        charge X.card b s k t c+(X.card-B.card)*c+(Y.card-X.card)*(X.card-c) ≤ B.card*X.card) :
    False := by
  let b := highFloor X.card y m
  obtain ⟨hb,hbx,hl,hu,hv⟩ := of_decide_eq_true (show decide (1 < b ∧ b ≤ X.card ∧
    m + 3*X.card + (X.card+y)*(b-1) < X.card*y + 7*(b-1) ∧
    m*X.card < charge X.card b s k t b + (X.card-m)*b+(y-X.card)*(X.card-b) ∧
    m*X.card < charge X.card b s k t X.card + (X.card-m)*X.card) = true from hc)
  have hp : 4 ≤ (atLeast X Y b).card := by
    apply high_count (q := 3) h hb hbx
    have hi := Nat.mul_le_mul_right (Y.card-y) (show b-1 ≤ X.card by omega)
    nlinarith only [hi,hl,hn,congrArg (fun z => z*(b-1)) he,
      congrArg (fun z => X.card*z) (Nat.sub_add_cancel hy),
      congrArg (fun z => (b-1)*z) (Nat.sub_add_cancel hy)]
  obtain ⟨c,hc₁,hc₂,hm⟩ := hcharge _ hb hp
  exact charge_endpoints hn hy hc₁ hc₂ s k t hu hv hm

theorem test_direction [NeZero p] (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (hy : X.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hbig : 257 ≤ p) (hm : B.card ≤ m) (ht : trial X.card m s k X.card)
    (hg : Expansion B q k) (hq : q ≤ 3) (hk : k ≤ loss B B d) (hs : loss X X d ≤ s) : False :=
  cost_conflict h (show max X.card (261-X.card-m) ≤ Y.card by omega) he hm ht
    (fun _ => accurate_charge hp hn hx hy he h hg hq hk hs)

end Ouyang
