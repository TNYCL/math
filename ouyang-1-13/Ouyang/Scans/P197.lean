module

public import Ouyang.Scans.P193
public import Ouyang.Tables.P197

/-!
197 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows197_9 : throughout 9 12 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_13 : throughout 13 16 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_17 : throughout 17 20 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_21 : throughout 21 24 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_25 : throughout 25 28 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_29 : throughout 29 32 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_33 : throughout 33 36 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_37 : throughout 37 40 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_41 : throughout 41 44 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_45 : throughout 45 48 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_49 : throughout 49 52 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_53 : throughout 53 56 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_57 : throughout 57 57 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_58 : throughout 58 58 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_59 : throughout 59 59 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_60 : throughout 60 60 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_61 : throughout 61 61 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_62 : throughout 62 62 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_63 : throughout 63 63 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_64 : throughout 64 64 (scanRow bank197 197) = true := by
  decide +kernel

private theorem rows197_65 : throughout 65 65 (scanRow bank197 197) = true := by
  decide +kernel

public theorem eliminated197 : Eliminated 197 :=
  clear_prime verified197 <|
    adjacent rows197_9 <|
    adjacent rows197_13 <|
    adjacent rows197_17 <|
    adjacent rows197_21 <|
    adjacent rows197_25 <|
    adjacent rows197_29 <|
    adjacent rows197_33 <|
    adjacent rows197_37 <|
    adjacent rows197_41 <|
    adjacent rows197_45 <|
    adjacent rows197_49 <|
    adjacent rows197_53 <|
    adjacent rows197_57 <|
    adjacent rows197_58 <|
    adjacent rows197_59 <|
    adjacent rows197_60 <|
    adjacent rows197_61 <|
    adjacent rows197_62 <|
    adjacent rows197_63 <|
    adjacent rows197_64 <|
    rows197_65

end Ouyang.Scans
