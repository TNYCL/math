module

public import Ouyang.Scans.P139
public import Ouyang.Tables.P149

/-!
149 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows149_9 : throughout 9 12 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_13 : throughout 13 16 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_17 : throughout 17 20 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_21 : throughout 21 24 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_25 : throughout 25 28 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_29 : throughout 29 32 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_33 : throughout 33 36 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_37 : throughout 37 40 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_41 : throughout 41 41 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_42 : throughout 42 42 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_43 : throughout 43 43 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_44 : throughout 44 44 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_45 : throughout 45 45 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_46 : throughout 46 46 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_47 : throughout 47 47 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_48 : throughout 48 48 (scanRow bank149 149) = true := by
  decide +kernel

private theorem rows149_49 : throughout 49 49 (scanRow bank149 149) = true := by
  decide +kernel

public theorem eliminated149 : Eliminated 149 :=
  clear_prime verified149 <|
    adjacent rows149_9 <|
    adjacent rows149_13 <|
    adjacent rows149_17 <|
    adjacent rows149_21 <|
    adjacent rows149_25 <|
    adjacent rows149_29 <|
    adjacent rows149_33 <|
    adjacent rows149_37 <|
    adjacent rows149_41 <|
    adjacent rows149_42 <|
    adjacent rows149_43 <|
    adjacent rows149_44 <|
    adjacent rows149_45 <|
    adjacent rows149_46 <|
    adjacent rows149_47 <|
    adjacent rows149_48 <|
    rows149_49

end Ouyang.Scans
