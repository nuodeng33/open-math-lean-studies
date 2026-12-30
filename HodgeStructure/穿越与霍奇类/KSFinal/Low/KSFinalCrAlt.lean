import KSFinalCrNormal

namespace KSFinal
noncomputable section
namespace Criterion
open Forms

variable {N : Type}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def blade (A B : Mat N) := halfWedge (A+B) - halfWedge A - halfWedge B
def skewPart (A : Mat N) := A-A.transpose

def simple (P Q : Mat N) : Four N := fun i j k l => P i j * Q k l

def switch₁ (P Q : Mat N) : Four N := fun i j k l => P i l * Q k j

def switch₂ (P Q : Mat N) : Four N := fun i j k l => -(P i k * Q l j)

def antisym (p : Four N) (i j k l : N) :=
  p i j k l - p j i k l - p i j l k + p j i l k

def symPair (p : Four N) (i j k l : N) :=
  antisym p i j k l + antisym p k l i j

def alt : Four N →ₗ[ℚ] Four N where
  toFun p i j k l := symPair p i j k l - symPair p i k j l + symPair p i l j k
  map_add' p q := by
    funext i j k l
    simp only [Pi.add_apply,symPair,antisym]
    abel
  map_smul' t p := by
    funext i j k l
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,symPair,antisym,mul_sub,mul_add]

theorem alt_val (p : Four N) (i j k l : N) :
    alt p i j k l=symPair p i j k l - symPair p i k j l + symPair p i l j k := rfl

theorem alt_simple (P Q : Mat N) :
    alt (simple P Q) = blade (skewPart P) (skewPart Q) := by
  funext i j k l
  simp only [alt_val,symPair,antisym,simple,blade,halfWedge,skewPart,
    Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,Pi.sub_apply]
  ring

theorem alt_switch₁ (P Q : Mat N) :
    alt (switch₁ P Q) = -blade (skewPart P) (skewPart Q) := by
  rw [← alt_simple]
  funext i j k l
  simp only [alt_val,symPair,antisym,simple,switch₁,Pi.neg_apply]
  abel

theorem alt_switch₂ (P Q : Mat N) :
    alt (switch₂ P Q) = -blade (skewPart P) (skewPart Q) := by
  rw [← alt_simple]
  funext i j k l
  simp only [alt_val,symPair,antisym,simple,switch₂,Pi.neg_apply]
  abel

theorem alt_square (P : Mat N) (h : P.transpose= -P) :
    alt (simple P P) = (8:ℚ) • halfWedge P := by
  rw [alt_simple,skewPart,h]
  funext i j k l
  simp only [blade,halfWedge,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

structure Alt (p : Four N) : Prop where
  first : ∀ i j k l, p j i k l = -p i j k l
  last : ∀ i j k l, p i j l k = -p i j k l
  flip : ∀ i j k l, p k l i j = p i j k l
  middle : ∀ i j k l, p i k j l = -p i j k l

theorem Alt.cycle {p : Four N} (h : Alt p) (i j k l : N) :
    p i l j k = p i j k l := by rw [h.middle i j l k,h.last i j k l,neg_neg]

theorem Alt.anti {p : Four N} (h : Alt p) (i j k l : N) :
    antisym p i j k l = 4 * p i j k l := by
  rw [antisym,h.first i j k l,h.first i j l k,h.last i j k l]
  ring

theorem Alt.sym {p : Four N} (h : Alt p) (i j k l : N) :
    symPair p i j k l = 8 * p i j k l := by
  rw [symPair,h.anti,h.anti,h.flip i j k l]
  ring

theorem Alt.value {p : Four N} (h : Alt p) : alt p = (24:ℚ) • p := by
  funext i j k l
  rw [alt_val,h.sym,h.sym,h.sym,h.middle i j k l,h.cycle i j k l]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end Criterion
end
end KSFinal
