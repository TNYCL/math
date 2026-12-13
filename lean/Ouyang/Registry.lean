module

public import Ouyang.Certificate

/-!
Each parameter group has a list of windows. Prove the computational certificates as closed
theorems so that the final scan need only read the windows.
-/
@[expose] public section
namespace Ouyang
open Finset

def Window.includes (z : Window) (s b c : ℕ) : Bool :=
  z.sl ≤ s && s ≤ z.sh && z.bl ≤ b && b ≤ z.bh && z.cl ≤ c && c ≤ z.ch

theorem Window.includes_iff (z : Window) (s b c : ℕ) :
    z.includes s b c = true ↔ z.contains s b c := by
  simp only [includes,contains,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

def Params.agrees (m m' : Params) : Bool :=
  m.n == m'.n && m.x == m'.x && m.k == m'.k && m.q == m'.q && m.p == m'.p && m.y == m'.y

theorem Params.eq_of_agrees {m m' : Params} (h : m.agrees m') : m=m' := by
  cases m
  cases m'
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

structure Bundle where
  m : Params
  windows : List Window

def testList (m : Params) : List Window → List Certificate → Bool
  | [], [] => true
  | z :: zs, a :: rest => a.check m z && testList m zs rest
  | _, _ => false

variable {p s b c q k : ℕ} [NeZero p] {X Y B : Finset (ZMod p)}

theorem testList_excludes (h : Profile X B Y s b c q k)
    {zs : List Window} {as : List Certificate}
    (ht : testList (paramsOf X B Y q k) zs as)
    (hw : zs.any (fun z => z.includes s b c)) : False := by
  induction zs generalizing as with
  | nil => simp at hw
  | cons z zs ih =>
    cases as with
    | nil => simp [testList] at ht
    | cons a rest =>
      obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp ht
      rcases Bool.or_eq_true_iff.mp hw with hz|hz
      · exact Certificate.excludes h ((Window.includes_iff ..).mp hz) a ha
      exact ih hr hz

def Bundle.Safe (u : Bundle) : Prop :=
  ∀ {p : ℕ} [NeZero p] {X B Y : Finset (ZMod p)} {s b c q k : ℕ},
    Profile X B Y s b c q k → u.m = paramsOf X B Y q k →
    u.windows.any (fun z => z.includes s b c) → False

theorem Bundle.verify (u : Bundle) (as : List Certificate)
    (h : testList u.m u.windows as) : u.Safe := by
  intro p _ X B Y s b c q k hp he hw
  rw [he] at h
  exact testList_excludes hp h hw

def Registry (us : List Bundle) : Prop := ∀ u ∈ us, u.Safe

theorem Registry.nil : Registry [] := by simp [Registry]

theorem Registry.cons {u : Bundle} {us : List Bundle} (hu : u.Safe) (ht : Registry us) :
    Registry (u :: us) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact hu
  exact ht v hv

def covered (us : List Bundle) (m : Params) (s b c : ℕ) : Bool :=
  us.any fun u => u.m.agrees m && u.windows.any fun z => z.includes s b c

theorem Registry.excludes {us : List Bundle} (hr : Registry us) (h : Profile X B Y s b c q k)
    (hw : covered us (paramsOf X B Y q k) s b c) : False := by
  obtain ⟨u,hu,hh⟩ := List.any_eq_true.mp hw
  obtain ⟨he,hz⟩ := Bool.and_eq_true_iff.mp hh
  exact hr u hu h (Params.eq_of_agrees he) hz

end Ouyang
