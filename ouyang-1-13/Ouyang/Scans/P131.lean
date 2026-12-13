module

public import Ouyang.Scans.P127
public import Ouyang.Tables.P131

/-!
131 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows131_9 : throughout 9 12 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_13 : throughout 13 16 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_17 : throughout 17 20 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_21 : throughout 21 24 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_25 : throughout 25 28 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_29 : throughout 29 32 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_33 : throughout 33 36 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_37 : throughout 37 37 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_38 : throughout 38 38 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_39 : throughout 39 39 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_40 : throughout 40 40 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_41 : throughout 41 41 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_42 : throughout 42 42 (scanRow bank131 131) = true := by
  decide +kernel

private theorem rows131_43 : throughout 43 43 (scanRow bank131 131) = true := by
  decide +kernel

public theorem eliminated131 : Eliminated 131 :=
  clear_prime verified131 <|
    adjacent rows131_9 <|
    adjacent rows131_13 <|
    adjacent rows131_17 <|
    adjacent rows131_21 <|
    adjacent rows131_25 <|
    adjacent rows131_29 <|
    adjacent rows131_33 <|
    adjacent rows131_37 <|
    adjacent rows131_38 <|
    adjacent rows131_39 <|
    adjacent rows131_40 <|
    adjacent rows131_41 <|
    adjacent rows131_42 <|
    rows131_43

end Ouyang.Scans
