import Ouyang.Certificate

/-!
Araştırma notunun 31 asalındaki sayısal örneği. Ana tablodaki katsayılar
yerine elle kontrolü kolaylaştıracak şekilde yuvarlanmış ağırlıklar.
-/
namespace Ouyang.Worked

def dimensions : Params := ⟨31,10,10,15,1,3⟩
def window : Window := ⟨5,5,7,9,7,10⟩

def proofData : Certificate :=
  ⟨-280000000,40000000,0,0,-2861276032,170080000,-189768300,[
    ⟨4200000000,.first⟩,
    ⟨700000000,.next⟩,
    ⟨300000000,.move true 5⟩,
    ⟨300000000,.move false 5⟩,
    ⟨4900,.square 4 3⟩,
    ⟨1,.cube 4 3⟩]⟩

theorem checked : proofData.check dimensions window := by decide +kernel

theorem upper : (proofData.total dimensions window).limit = -90011332800 := by decide +kernel

theorem margin :
    31*proofData.lowG+30*(proofData.lowX+proofData.lowY) -
      (proofData.total dimensions window).limit = 721126808 := by decide +kernel

#print axioms Ouyang.Worked.checked

end Ouyang.Worked
