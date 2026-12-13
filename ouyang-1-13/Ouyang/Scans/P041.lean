module

public import Ouyang.Scans.P037
public import Ouyang.Tables.P041

/-!
41 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows41_9 : throughout 9 9 (scanRow bank41 41) = true := by
  decide +kernel

private theorem rows41_10 : throughout 10 10 (scanRow bank41 41) = true := by
  decide +kernel

private theorem rows41_11 : throughout 11 11 (scanRow bank41 41) = true := by
  decide +kernel

private theorem rows41_12 : throughout 12 12 (scanRow bank41 41) = true := by
  decide +kernel

private theorem rows41_13 : throughout 13 13 (scanRow bank41 41) = true := by
  decide +kernel

public theorem eliminated41 : Eliminated 41 :=
  clear_prime verified41 <|
    adjacent rows41_9 <|
    adjacent rows41_10 <|
    adjacent rows41_11 <|
    adjacent rows41_12 <|
    rows41_13

end Ouyang.Scans
