module

public import Ouyang.Scans.P137
public import Ouyang.Tables.P139

/-!
139 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows139_9 : throughout 9 12 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_13 : throughout 13 16 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_17 : throughout 17 20 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_21 : throughout 21 24 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_25 : throughout 25 28 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_29 : throughout 29 32 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_33 : throughout 33 36 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_37 : throughout 37 40 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_41 : throughout 41 41 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_42 : throughout 42 42 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_43 : throughout 43 43 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_44 : throughout 44 44 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_45 : throughout 45 45 (scanRow bank139 139) = true := by
  decide +kernel

private theorem rows139_46 : throughout 46 46 (scanRow bank139 139) = true := by
  decide +kernel

public theorem eliminated139 : Eliminated 139 :=
  clear_prime verified139 <|
    adjacent rows139_9 <|
    adjacent rows139_13 <|
    adjacent rows139_17 <|
    adjacent rows139_21 <|
    adjacent rows139_25 <|
    adjacent rows139_29 <|
    adjacent rows139_33 <|
    adjacent rows139_37 <|
    adjacent rows139_41 <|
    adjacent rows139_42 <|
    adjacent rows139_43 <|
    adjacent rows139_44 <|
    adjacent rows139_45 <|
    rows139_46

end Ouyang.Scans
