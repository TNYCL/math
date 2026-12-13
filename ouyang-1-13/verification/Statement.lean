import Ouyang

/-!
Ana sonuçların ifadeleri. Varsayımdan sonuç kısmına kadar okuyabilmek
için kısaltmalardan kullanılanları da gösteriyoruz.
-/
#print Ouyang.row
#print Ouyang.restricted
#print Ouyang.ValidMap
#print Ouyang.LowerBound
#print Ouyang.Conjecture
#print Ouyang.functionSumset
#check Ouyang.ouyang_1_13
#check Ouyang.ouyang_function
#check Ouyang.sharp_for_sizes
#check Ouyang.literal_fails
#print axioms Ouyang.ouyang_1_13
#print axioms Ouyang.ouyang_function
#print axioms Ouyang.sharp_for_sizes
#print axioms Ouyang.literal_fails
#check Ouyang.bound_iff
#print axioms Ouyang.bound_iff

-- Bu üç ifadede projeye özgü tanım kullanılmıyor.
#check Ouyang.ouyang_explicit
#check Ouyang.ouyang_explicit_iff
#check Ouyang.exact_minimum
#print axioms Ouyang.ouyang_explicit
#print axioms Ouyang.ouyang_explicit_iff
#print axioms Ouyang.exact_minimum

-- Boyut koşulundaki katsayının en küçük değeri ve Lev örneği.
#check Ouyang.lev_seventeen
#check Ouyang.lev_family
#check Ouyang.coefficient_failure
#check Ouyang.coefficient_iff
#print axioms Ouyang.lev_seventeen
#print axioms Ouyang.lev_family
#print axioms Ouyang.coefficient_failure
#print axioms Ouyang.coefficient_iff

-- Çıktıyı elle denetlemenin yanı sıra beklenmeyen aksiyom durumunda işlemi durdur.
open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [`Ouyang.ouyang_1_13, `Ouyang.ouyang_function, `Ouyang.sharp_for_sizes,
      `Ouyang.literal_fails, `Ouyang.bound_iff, `Ouyang.ouyang_explicit,
      `Ouyang.ouyang_explicit_iff, `Ouyang.exact_minimum,
      `Ouyang.lev_seventeen, `Ouyang.lev_family, `Ouyang.coefficient_failure,
      `Ouyang.coefficient_iff] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "Teorem bulunamadı {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} için beklenmeyen aksiyom {ax}"
