module

public import Ouyang.Scans.P167
public import Ouyang.Tables.P173

/-!
173 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows173_9 : throughout 9 12 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_13 : throughout 13 16 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_17 : throughout 17 20 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_21 : throughout 21 24 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_25 : throughout 25 28 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_29 : throughout 29 32 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_33 : throughout 33 36 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_37 : throughout 37 40 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_41 : throughout 41 44 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_45 : throughout 45 48 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_49 : throughout 49 49 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_50 : throughout 50 50 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_51 : throughout 51 51 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_52 : throughout 52 52 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_53 : throughout 53 53 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_54 : throughout 54 54 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_55 : throughout 55 55 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_56 : throughout 56 56 (scanRow bank173 173) = true := by
  decide +kernel

private theorem rows173_57 : throughout 57 57 (scanRow bank173 173) = true := by
  decide +kernel

public theorem eliminated173 : Eliminated 173 :=
  clear_prime verified173 <|
    adjacent rows173_9 <|
    adjacent rows173_13 <|
    adjacent rows173_17 <|
    adjacent rows173_21 <|
    adjacent rows173_25 <|
    adjacent rows173_29 <|
    adjacent rows173_33 <|
    adjacent rows173_37 <|
    adjacent rows173_41 <|
    adjacent rows173_45 <|
    adjacent rows173_49 <|
    adjacent rows173_50 <|
    adjacent rows173_51 <|
    adjacent rows173_52 <|
    adjacent rows173_53 <|
    adjacent rows173_54 <|
    adjacent rows173_55 <|
    adjacent rows173_56 <|
    rows173_57

end Ouyang.Scans
