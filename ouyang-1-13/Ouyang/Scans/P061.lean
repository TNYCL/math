module

public import Ouyang.Scans.P059
public import Ouyang.Tables.P061

/-!
61 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows61_9 : throughout 9 12 (scanRow bank61 61) = true := by
  decide +kernel

private theorem rows61_13 : throughout 13 13 (scanRow bank61 61) = true := by
  decide +kernel

private theorem rows61_14 : throughout 14 14 (scanRow bank61 61) = true := by
  decide +kernel

private theorem rows61_15 : throughout 15 15 (scanRow bank61 61) = true := by
  decide +kernel

private theorem rows61_16 : throughout 16 16 (scanRow bank61 61) = true := by
  decide +kernel

private theorem rows61_17 : throughout 17 17 (scanRow bank61 61) = true := by
  decide +kernel

private theorem rows61_18 : throughout 18 18 (scanRow bank61 61) = true := by
  decide +kernel

private theorem rows61_19 : throughout 19 19 (scanRow bank61 61) = true := by
  decide +kernel

private theorem rows61_20 : throughout 20 20 (scanRow bank61 61) = true := by
  decide +kernel

public theorem eliminated61 : Eliminated 61 :=
  clear_prime verified61 <|
    adjacent rows61_9 <|
    adjacent rows61_13 <|
    adjacent rows61_14 <|
    adjacent rows61_15 <|
    adjacent rows61_16 <|
    adjacent rows61_17 <|
    adjacent rows61_18 <|
    adjacent rows61_19 <|
    rows61_20

end Ouyang.Scans
