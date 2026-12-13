module

public import Ouyang.Scans.P043
public import Ouyang.Tables.P047

/-!
47 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows47_9 : throughout 9 9 (scanRow bank47 47) = true := by
  decide +kernel

private theorem rows47_10 : throughout 10 10 (scanRow bank47 47) = true := by
  decide +kernel

private theorem rows47_11 : throughout 11 11 (scanRow bank47 47) = true := by
  decide +kernel

private theorem rows47_12 : throughout 12 12 (scanRow bank47 47) = true := by
  decide +kernel

private theorem rows47_13 : throughout 13 13 (scanRow bank47 47) = true := by
  decide +kernel

private theorem rows47_14 : throughout 14 14 (scanRow bank47 47) = true := by
  decide +kernel

private theorem rows47_15 : throughout 15 15 (scanRow bank47 47) = true := by
  decide +kernel

public theorem eliminated47 : Eliminated 47 :=
  clear_prime verified47 <|
    adjacent rows47_9 <|
    adjacent rows47_10 <|
    adjacent rows47_11 <|
    adjacent rows47_12 <|
    adjacent rows47_13 <|
    adjacent rows47_14 <|
    rows47_15

end Ouyang.Scans
