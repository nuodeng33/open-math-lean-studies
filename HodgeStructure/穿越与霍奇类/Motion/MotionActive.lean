import MotionHalf

noncomputable section
namespace PeriodMotion
open Matrix Finset

variable {F : Type*} [Field F] [CharZero F]

def extend (F : Type*) [Field F] [CharZero F] : Table →+* Matrix Point Point F :=
  (Rat.castHom F).mapMatrix

def active (j : F) := extend F (Γ 0 * rot) + j • extend F (Γ 1 * rot)

theorem twoDirections (j : F) :
    active j = extend F (Γ 1) - j • extend F (Γ 0) := by
  rw [active,rightZero,rightOne,map_neg,smul_neg,sub_eq_add_neg]

theorem halfRank {j : F} (hj : j*j = -1) : (active j).rank = 512 := by
  have a : extend F (Γ 1) * extend F (Γ 1) = -1 := by
    rw [←map_mul,square1,map_neg,map_one]
  have b : extend F (Γ 0) * extend F (Γ 0) = -1 := by
    rw [←map_mul,square0,map_neg,map_one]
  have c : extend F (Γ 1) * extend F (Γ 0) = -(extend F (Γ 0)*extend F (Γ 1)) := by
    rw [←map_mul,←map_mul,anticomm (i:=1) (j:=0) (by decide),map_neg]
  have he := halfPencil hj a b c
  rw [pointSize,←twoDirections] at he
  omega

theorem chosenSide {j : F} (hj : j*j = -1) :
    extend F rot * active j = j • active j := by
  rw [twoDirections,mul_sub,mul_smul_comm,←map_mul,←map_mul,rotate1,rotate0,map_neg,
      smul_sub,←SemigroupAction.mul_smul,hj,neg_one_smul,smul_neg]
  abel

theorem twoExtra {j : F} (hj : j*j = -1) :
    512*(active j).rank + 2 = 262146 := by
  rw [halfRank hj]

end PeriodMotion
