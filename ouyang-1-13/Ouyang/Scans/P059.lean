module

public import Ouyang.Scans.P053
public import Ouyang.Tables.P059

/-!
59 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows59_9 : throughout 9 12 (scanRow bank59 59) = true := by
  decide +kernel

private theorem rows59_13 : throughout 13 13 (scanRow bank59 59) = true := by
  decide +kernel

private theorem rows59_14 : throughout 14 14 (scanRow bank59 59) = true := by
  decide +kernel

private theorem rows59_15 : throughout 15 15 (scanRow bank59 59) = true := by
  decide +kernel

private theorem rows59_16 : throughout 16 16 (scanRow bank59 59) = true := by
  decide +kernel

private theorem rows59_17 : throughout 17 17 (scanRow bank59 59) = true := by
  decide +kernel

private theorem rows59_18 : throughout 18 18 (scanRow bank59 59) = true := by
  decide +kernel

private theorem rows59_19 : throughout 19 19 (scanRow bank59 59) = true := by
  decide +kernel

public theorem eliminated59 : Eliminated 59 :=
  clear_prime verified59 <|
    adjacent rows59_9 <|
    adjacent rows59_13 <|
    adjacent rows59_14 <|
    adjacent rows59_15 <|
    adjacent rows59_16 <|
    adjacent rows59_17 <|
    adjacent rows59_18 <|
    rows59_19

end Ouyang.Scans
