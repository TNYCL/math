module

public import Ouyang.Scans.P061
public import Ouyang.Tables.P067

/-!
67 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows67_9 : throughout 9 12 (scanRow bank67 67) = true := by
  decide +kernel

private theorem rows67_13 : throughout 13 16 (scanRow bank67 67) = true := by
  decide +kernel

private theorem rows67_17 : throughout 17 17 (scanRow bank67 67) = true := by
  decide +kernel

private theorem rows67_18 : throughout 18 18 (scanRow bank67 67) = true := by
  decide +kernel

private theorem rows67_19 : throughout 19 19 (scanRow bank67 67) = true := by
  decide +kernel

private theorem rows67_20 : throughout 20 20 (scanRow bank67 67) = true := by
  decide +kernel

private theorem rows67_21 : throughout 21 21 (scanRow bank67 67) = true := by
  decide +kernel

private theorem rows67_22 : throughout 22 22 (scanRow bank67 67) = true := by
  decide +kernel

public theorem eliminated67 : Eliminated 67 :=
  clear_prime verified67 <|
    adjacent rows67_9 <|
    adjacent rows67_13 <|
    adjacent rows67_17 <|
    adjacent rows67_18 <|
    adjacent rows67_19 <|
    adjacent rows67_20 <|
    adjacent rows67_21 <|
    rows67_22

end Ouyang.Scans
