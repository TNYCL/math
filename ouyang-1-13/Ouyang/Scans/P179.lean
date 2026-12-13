module

public import Ouyang.Scans.P173
public import Ouyang.Tables.P179

/-!
179 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows179_9 : throughout 9 12 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_13 : throughout 13 16 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_17 : throughout 17 20 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_21 : throughout 21 24 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_25 : throughout 25 28 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_29 : throughout 29 32 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_33 : throughout 33 36 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_37 : throughout 37 40 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_41 : throughout 41 44 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_45 : throughout 45 48 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_49 : throughout 49 52 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_53 : throughout 53 53 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_54 : throughout 54 54 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_55 : throughout 55 55 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_56 : throughout 56 56 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_57 : throughout 57 57 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_58 : throughout 58 58 (scanRow bank179 179) = true := by
  decide +kernel

private theorem rows179_59 : throughout 59 59 (scanRow bank179 179) = true := by
  decide +kernel

public theorem eliminated179 : Eliminated 179 :=
  clear_prime verified179 <|
    adjacent rows179_9 <|
    adjacent rows179_13 <|
    adjacent rows179_17 <|
    adjacent rows179_21 <|
    adjacent rows179_25 <|
    adjacent rows179_29 <|
    adjacent rows179_33 <|
    adjacent rows179_37 <|
    adjacent rows179_41 <|
    adjacent rows179_45 <|
    adjacent rows179_49 <|
    adjacent rows179_53 <|
    adjacent rows179_54 <|
    adjacent rows179_55 <|
    adjacent rows179_56 <|
    adjacent rows179_57 <|
    adjacent rows179_58 <|
    rows179_59

end Ouyang.Scans
