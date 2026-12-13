module

public import Ouyang.Scans.P211
public import Ouyang.Tables.P223

/-!
223 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows223_9 : throughout 9 12 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_13 : throughout 13 16 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_17 : throughout 17 20 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_21 : throughout 21 24 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_25 : throughout 25 28 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_29 : throughout 29 32 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_33 : throughout 33 36 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_37 : throughout 37 40 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_41 : throughout 41 44 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_45 : throughout 45 48 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_49 : throughout 49 52 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_53 : throughout 53 56 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_57 : throughout 57 60 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_61 : throughout 61 64 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_65 : throughout 65 68 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_69 : throughout 69 69 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_70 : throughout 70 70 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_71 : throughout 71 71 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_72 : throughout 72 72 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_73 : throughout 73 73 (scanRow bank223 223) = true := by
  decide +kernel

private theorem rows223_74 : throughout 74 74 (scanRow bank223 223) = true := by
  decide +kernel

public theorem eliminated223 : Eliminated 223 :=
  clear_prime verified223 <|
    adjacent rows223_9 <|
    adjacent rows223_13 <|
    adjacent rows223_17 <|
    adjacent rows223_21 <|
    adjacent rows223_25 <|
    adjacent rows223_29 <|
    adjacent rows223_33 <|
    adjacent rows223_37 <|
    adjacent rows223_41 <|
    adjacent rows223_45 <|
    adjacent rows223_49 <|
    adjacent rows223_53 <|
    adjacent rows223_57 <|
    adjacent rows223_61 <|
    adjacent rows223_65 <|
    adjacent rows223_69 <|
    adjacent rows223_70 <|
    adjacent rows223_71 <|
    adjacent rows223_72 <|
    adjacent rows223_73 <|
    rows223_74

end Ouyang.Scans
