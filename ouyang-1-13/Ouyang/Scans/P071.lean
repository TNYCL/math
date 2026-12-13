module

public import Ouyang.Scans.P067
public import Ouyang.Tables.P071

/-!
71 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows71_9 : throughout 9 12 (scanRow bank71 71) = true := by
  decide +kernel

private theorem rows71_13 : throughout 13 16 (scanRow bank71 71) = true := by
  decide +kernel

private theorem rows71_17 : throughout 17 17 (scanRow bank71 71) = true := by
  decide +kernel

private theorem rows71_18 : throughout 18 18 (scanRow bank71 71) = true := by
  decide +kernel

private theorem rows71_19 : throughout 19 19 (scanRow bank71 71) = true := by
  decide +kernel

private theorem rows71_20 : throughout 20 20 (scanRow bank71 71) = true := by
  decide +kernel

private theorem rows71_21 : throughout 21 21 (scanRow bank71 71) = true := by
  decide +kernel

private theorem rows71_22 : throughout 22 22 (scanRow bank71 71) = true := by
  decide +kernel

private theorem rows71_23 : throughout 23 23 (scanRow bank71 71) = true := by
  decide +kernel

public theorem eliminated71 : Eliminated 71 :=
  clear_prime verified71 <|
    adjacent rows71_9 <|
    adjacent rows71_13 <|
    adjacent rows71_17 <|
    adjacent rows71_18 <|
    adjacent rows71_19 <|
    adjacent rows71_20 <|
    adjacent rows71_21 <|
    adjacent rows71_22 <|
    rows71_23

end Ouyang.Scans
