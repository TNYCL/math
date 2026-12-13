module

public import Ouyang.Scans.P101
public import Ouyang.Tables.P103

/-!
103 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows103_9 : throughout 9 12 (scanRow bank103 103) = true := by
  decide +kernel

private theorem rows103_13 : throughout 13 16 (scanRow bank103 103) = true := by
  decide +kernel

private theorem rows103_17 : throughout 17 20 (scanRow bank103 103) = true := by
  decide +kernel

private theorem rows103_21 : throughout 21 24 (scanRow bank103 103) = true := by
  decide +kernel

private theorem rows103_25 : throughout 25 28 (scanRow bank103 103) = true := by
  decide +kernel

private theorem rows103_29 : throughout 29 29 (scanRow bank103 103) = true := by
  decide +kernel

private theorem rows103_30 : throughout 30 30 (scanRow bank103 103) = true := by
  decide +kernel

private theorem rows103_31 : throughout 31 31 (scanRow bank103 103) = true := by
  decide +kernel

private theorem rows103_32 : throughout 32 32 (scanRow bank103 103) = true := by
  decide +kernel

private theorem rows103_33 : throughout 33 33 (scanRow bank103 103) = true := by
  decide +kernel

private theorem rows103_34 : throughout 34 34 (scanRow bank103 103) = true := by
  decide +kernel

public theorem eliminated103 : Eliminated 103 :=
  clear_prime verified103 <|
    adjacent rows103_9 <|
    adjacent rows103_13 <|
    adjacent rows103_17 <|
    adjacent rows103_21 <|
    adjacent rows103_25 <|
    adjacent rows103_29 <|
    adjacent rows103_30 <|
    adjacent rows103_31 <|
    adjacent rows103_32 <|
    adjacent rows103_33 <|
    rows103_34

end Ouyang.Scans
