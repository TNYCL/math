import Mathlib.Tactic.Ring

/-! The polynomial expansion in the proof of the direction bound. -/
namespace Ouyang.Worked

theorem difference (x a : ℤ) :
    7*((5*x+2*a)*(5*x+2*a-10)-100*x)-25*((2*x+a-5)*(3*x+a+20)) =
      25*x*(x-67)+5*(3*x-103)*a+3*a^2+2500 := by
  ring

end Ouyang.Worked
