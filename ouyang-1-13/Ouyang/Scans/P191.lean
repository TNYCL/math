module

public import Ouyang.Scans.P181
public import Ouyang.Tables.P191

/-!
191 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows191_9 : throughout 9 12 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_13 : throughout 13 16 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_17 : throughout 17 20 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_21 : throughout 21 24 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_25 : throughout 25 28 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_29 : throughout 29 32 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_33 : throughout 33 36 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_37 : throughout 37 40 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_41 : throughout 41 44 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_45 : throughout 45 48 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_49 : throughout 49 52 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_53 : throughout 53 56 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_57 : throughout 57 57 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_58 : throughout 58 58 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_59 : throughout 59 59 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_60 : throughout 60 60 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_61 : throughout 61 61 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_62 : throughout 62 62 (scanRow bank191 191) = true := by
  decide +kernel

private theorem rows191_63 : throughout 63 63 (scanRow bank191 191) = true := by
  decide +kernel

public theorem eliminated191 : Eliminated 191 :=
  clear_prime verified191 <|
    adjacent rows191_9 <|
    adjacent rows191_13 <|
    adjacent rows191_17 <|
    adjacent rows191_21 <|
    adjacent rows191_25 <|
    adjacent rows191_29 <|
    adjacent rows191_33 <|
    adjacent rows191_37 <|
    adjacent rows191_41 <|
    adjacent rows191_45 <|
    adjacent rows191_49 <|
    adjacent rows191_53 <|
    adjacent rows191_57 <|
    adjacent rows191_58 <|
    adjacent rows191_59 <|
    adjacent rows191_60 <|
    adjacent rows191_61 <|
    adjacent rows191_62 <|
    rows191_63

end Ouyang.Scans
