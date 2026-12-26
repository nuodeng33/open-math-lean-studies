import SixTauRawProjection
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
/- Alternative to a large raw-only end-ID reduction: all values below are literal
proposals exported from the exact original Python operation order.
Each stage is separately kernel checked against the original raw operations.
-/
abbrev TauRaw := RawOnly sixTauOps
def rn (i:ℕ):TauRaw:=⟨some (.node i)⟩
def rq (a:ℤ) (b:ℕ):TauRaw:=RawOnly.rat ((a:ℚ)/(b:ℚ))
def rawLit_Y : Array TauRaw := #[rq (0) 1,rq (0) 1,rq (0) 1,rn 36,rq (0) 1,rn 35,rn 34,rn 33,rn 32,rn 31,rn 30,rn 29,rn 28,rn 27,rn 26,rn 25,rn 24,rn 23,rn 22,rn 21,rn 20,rn 19,rn 18,rn 17,rn 16,rn 15,rn 14,rn 12,rn 13,rq (1) 1,rq (0) 1,rq (0) 1,rq (1) 1]
def rawLit_H : Array TauRaw := #[rq (0) 1,rq (0) 1,rq (0) 1,rn 47,rq (0) 1,rn 8,rq (1) 1,rq (0) 1,rq (1) 1]
def rawLit_L : Array TauRaw := #[rq (0) 1,rn 43,rq (-3) 2,rq (0) 1,rq (1) 1]
def rawLit_Tprior : Array TauRaw := #[rq (0) 1,rq (0) 1,rn 56,rq (0) 1,rn 60,rn 61,rn 62,rn 64,rq (-3) 2,rn 65,rq (-1) 2,rq (0) 1,rq (1) 1]
def rawLit_Tfirst : Array TauRaw := #[rq (0) 1,rq (0) 1,rn 56,rn 72,rn 74,rn 61,rn 75,rn 64,rq (-3) 2,rn 65,rq (-1) 2,rq (0) 1,rq (1) 1]
def rawLit_Tsecond : Array TauRaw := #[rn 78,rq (0) 1,rn 80,rn 82,rn 74,rn 83,rn 75,rn 64,rq (-3) 2,rn 65,rq (-1) 2,rq (0) 1,rq (1) 1]
def rawLit_T : Array TauRaw := #[rn 78,rq (0) 1,rn 80,rn 85,rn 74,rn 83,rn 75,rn 64,rq (-3) 2,rn 65,rq (-1) 2,rq (0) 1,rq (1) 1]
def rawLit_G : Array TauRaw := #[rn 4,rn 10,rn 3,rn 87,rn 2,rn 88,rn 89,rn 64,rn 90,rn 65,rq (-1) 2,rq (0) 1,rq (1) 1]
def rawLit_Fstages : Array (Array TauRaw) := #[#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 162,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 179,rn 162,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 201,rn 179,rn 162,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 221,rn 201,rn 179,rn 162,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 246,rn 221,rn 201,rn 179,rn 162,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 268,rn 246,rn 221,rn 201,rn 179,rn 162,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rq (0) 1,rn 293,rn 268,rn 246,rn 221,rn 201,rn 179,rn 162,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rq (0) 1,rn 315,rn 293,rn 268,rn 246,rn 221,rn 201,rn 179,rn 162,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rq (0) 1,rn 340,rn 315,rn 293,rn 268,rn 246,rn 221,rn 201,rn 179,rn 162,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1],#[rq (0) 1,rn 362,rn 340,rn 315,rn 293,rn 268,rn 246,rn 221,rn 201,rn 179,rn 162,rn 144,rn 131,rn 117,rn 108,rn 100,rn 94,rn 91,rq (1) 2,rq (0) 1,rq (1) 1]]
def rawLit_W : Array TauRaw := #[rn 366,rn 368,rn 377,rn 383,rn 396,rn 406,rn 423,rn 437,rn 458,rn 476,rn 499,rn 521,rn 537]
def rawLit_a : TauRaw := rn 537
def rawLit_c : TauRaw := rn 539
def rawLit_A : TauRaw := rn 68
def rawLit_B : TauRaw := rn 71
def rawLit_gh : TauRaw := rn 66
def rawLit_h : TauRaw := rn 54
def rawLit_d : TauRaw := rq (-3) 2
def rawLit_e : TauRaw := rn 43
def rawLit_z : TauRaw := rn 47
def rawLit_J0 : Array TauRaw := #[rn 78,rn 557,rn 559,rn 85,rn 560,rn 83,rn 75,rn 64,rq (-3) 2,rn 65,rq (-1) 2,rq (0) 1,rq (1) 1]
def rawLit_D0 : Array TauRaw := #[rq (0) 1,rn 561,rn 562,rn 47,rn 6,rn 8,rq (1) 1,rq (0) 1,rq (1) 1]
def rawLit_p : TauRaw := rn 565
def rawLit_J1 : Array TauRaw := #[rn 78,rn 557,rn 559,rn 567,rn 560,rn 569,rn 570,rn 64,rn 571,rn 65,rq (-1) 2,rq (0) 1,rq (1) 1]
def rawLit_D1 : Array TauRaw := #[rq (0) 1,rn 561,rn 580,rn 47,rn 6,rn 8,rq (1) 1,rq (0) 1,rq (1) 1]
def rawLit_D2 : Array TauRaw := #[rq (0) 1,rn 590,rn 580,rn 47,rn 6,rn 8,rq (1) 1,rq (0) 1,rq (1) 1]
def rawLit_w : TauRaw := rn 603
def rawLit_J2 : Array TauRaw := #[rn 78,rn 557,rn 621,rn 567,rn 560,rn 569,rn 570,rn 64,rn 571,rn 65,rq (-1) 2,rq (0) 1,rq (1) 1]
def rawLit_J3 : Array TauRaw := #[rn 78,rn 636,rn 621,rn 567,rn 560,rn 569,rn 570,rn 64,rn 571,rn 65,rq (-1) 2,rq (0) 1,rq (1) 1]
def rawLit_wh : TauRaw := rn 653
def rawLit_out : Array TauRaw := #[rn 521,rn 541,rn 543,rn 545,rn 548,rn 552,rn 556]
def rawLit_result : Array TauRaw := #[rn 521,rn 541,rn 543,rn 545,rn 548,rn 552,rn 556,rn 665,rn 678,rn 695,rn 709,rn 719]

def rawTauProd := rawProduct6 (rn 11) (rn 37)
def rawTauResid (J D:Array TauRaw) (w wh:TauRaw) (i:ℕ):TauRaw :=
  (rawLit_Fstages[20]!)[i]!-rawTauProd J D i-(if i≤12 then w*rawLit_T[i]! else 0)-(if i≤8 then wh*rawLit_H[i]! else 0)
def rawTauFStep (F:Array TauRaw) (p:ℕ):Array TauRaw :=
  let i:=32-p
  F.set! (i-12) (rawLit_Y[i]!-rawTauProd F rawLit_G i)


end
end ChapterSixVolume
