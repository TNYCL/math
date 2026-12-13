module

public import Ouyang.Scans.P047
public import Ouyang.Tables.P053

/-!
53 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows53_9 : throughout 9 9 (scanRow bank53 53) = true := by
  decide +kernel

private theorem rows53_10 : throughout 10 10 (scanRow bank53 53) = true := by
  decide +kernel

private theorem rows53_11 : throughout 11 11 (scanRow bank53 53) = true := by
  decide +kernel

private theorem rows53_12 : throughout 12 12 (scanRow bank53 53) = true := by
  decide +kernel

private theorem rows53_13 : throughout 13 13 (scanRow bank53 53) = true := by
  decide +kernel

private theorem rows53_14 : throughout 14 14 (scanRow bank53 53) = true := by
  decide +kernel

private theorem rows53_15 : throughout 15 15 (scanRow bank53 53) = true := by
  decide +kernel

private theorem rows53_16 : throughout 16 16 (scanRow bank53 53) = true := by
  decide +kernel

private theorem rows53_17 : throughout 17 17 (scanRow bank53 53) = true := by
  decide +kernel

public theorem eliminated53 : Eliminated 53 :=
  clear_prime verified53 <|
    adjacent rows53_9 <|
    adjacent rows53_10 <|
    adjacent rows53_11 <|
    adjacent rows53_12 <|
    adjacent rows53_13 <|
    adjacent rows53_14 <|
    adjacent rows53_15 <|
    adjacent rows53_16 <|
    rows53_17

end Ouyang.Scans
