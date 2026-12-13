module

public import Ouyang.Scans.P097
public import Ouyang.Tables.P101

/-!
101 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows101_9 : throughout 9 12 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_13 : throughout 13 16 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_17 : throughout 17 20 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_21 : throughout 21 24 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_25 : throughout 25 25 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_26 : throughout 26 26 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_27 : throughout 27 27 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_28 : throughout 28 28 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_29 : throughout 29 29 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_30 : throughout 30 30 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_31 : throughout 31 31 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_32 : throughout 32 32 (scanRow bank101 101) = true := by
  decide +kernel

private theorem rows101_33 : throughout 33 33 (scanRow bank101 101) = true := by
  decide +kernel

public theorem eliminated101 : Eliminated 101 :=
  clear_prime verified101 <|
    adjacent rows101_9 <|
    adjacent rows101_13 <|
    adjacent rows101_17 <|
    adjacent rows101_21 <|
    adjacent rows101_25 <|
    adjacent rows101_26 <|
    adjacent rows101_27 <|
    adjacent rows101_28 <|
    adjacent rows101_29 <|
    adjacent rows101_30 <|
    adjacent rows101_31 <|
    adjacent rows101_32 <|
    rows101_33

end Ouyang.Scans
