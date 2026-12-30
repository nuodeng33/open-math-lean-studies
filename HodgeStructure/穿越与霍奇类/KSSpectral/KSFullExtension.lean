import KSFullHodge
import KSFullDecode
import KSFullAxisSpin

namespace KSFull
noncomputable section
open KSClifford
open scoped Matrix

variable (L : Type*) [Field L] [CharZero L]

abbrev M := Matrix C C L

def base : QMat →+* M L := (Rat.castHom L).mapMatrix

theorem change_apply (A : QMat) (i j : C) : base L A i j = Rat.castHom L (A i j) := rfl

theorem change_transpose (A : QMat) :
    base L Aᵀ = (base L A)ᵀ := rfl

theorem change_smul (t : ℚ) (A : QMat) :
    base L (t • A) = (Rat.castHom L t) • base L A := by
  ext i j
  simp only [change_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

def fibre : KSClifford.System L Axis C where
  χ := base L actual.χ
  dual := base L actual.dual
  inverse := by rw [←map_mul,actual.inverse,map_one]
  inverse' := by rw [←map_mul,actual.inverse',map_one]
  skew := by rw [←change_transpose,actual.skew,map_neg]
  E := fun i => base L (actual.E i)
  ν := fun i => Rat.castHom L (actual.ν i)
  nz := fun i => (map_ne_zero_iff _ (Rat.castHom L).injective).mpr (actual.nz i)
  sq := by intro i; rw [←map_mul,actual.sq,change_smul,map_one]
  anti := by intro i j h; rw [←map_mul,←map_mul,actual.anti i j h,map_neg]
  compat := by intro i; rw [←map_mul,←change_transpose,actual.compat,map_neg]

theorem fibreP (i : Axis) : (fibre L).P i = base L (actual.P i) := by
  change base L (actual.E i) * base L actual.χ = _
  rw [←map_mul,KSClifford.System.P]

theorem fibreNu (i : Axis) : (fibre L).ν i = Rat.castHom L (actual.ν i) := rfl

theorem fibreOmega (a b c d : C) :
    (fibre L).omega a b c d = Rat.castHom L (observedQ a b c d) := by
  rw [actualOmega]
  simp only [KSClifford.System.omega,fibreP,fibreNu,sq4,change_apply,
     map_sum,map_inv₀,map_mul,map_add,map_sub]

theorem fibreChi (i j : C) : (fibre L).χ i j = (chi i j:L) := by
  change base L (rational chi) i j = _
  rw [change_apply,rational_apply,map_intCast]

/-- Actual integral Fourier output, read over any characteristic-zero
field. The normalization was already performed in the integral packet. -/
def zL (a b c d : C) := (lift4 transformed a b c d:L)

theorem overField :
    zL L = fun a b c d => (-5632:L)*(fibre L).omega a b c d +
      (-1536:L)*sq4 (fibre L).χ a b c d := by
  funext a b c d
  rw [zL,fibreOmega,observedQ,measuredOmega,map_intCast,transformedEq]
  have h : lift4 z a b c d =
     -5632*lift4 omega a b c d - 1536*square chi a b c d := by
    change lift4 z a b c d = -5632*lift4 omega a b c d - 1536*square (mat chiS) a b c d
    rw [←lastEq]
    exact closedForm _ _ _ _
  rw [h]
  simp only [square,sq4,fibreChi,Int.cast_add,Int.cast_mul,Int.cast_neg,
    Int.cast_ofNat,sub_eq_add_neg,neg_mul]

theorem arbitraryPlane (X Y : Axis → L) (hx : (fibre L).dot X X = 1)
    (hy : (fibre L).dot Y Y = 1) (h : (fibre L).dot X Y = 0) :
    (fibre L).rotation X Y * (fibre L).rotation X Y = -1 ∧
    Pure₂ ((fibre L).rotation X Y) (fibre L).χ ∧
    (∀ a, (fibre L).dot X a = 0 → (fibre L).dot Y a = 0 →
      Pure₂ ((fibre L).rotation X Y) ((fibre L).plane a)) ∧
    Pure₄ ((fibre L).rotation X Y) (fibre L).omega ∧
    Pure₄ ((fibre L).rotation X Y) (zL L) := by
  have e := (fibre L).pureChi h
  have f := (fibre L).pureOmega h
  refine ⟨(fibre L).complex _ _ hx hy h,e,(fibre L).purePlane h,f,?_⟩
  rw [overField]
  exact pureLinear _ f (pureSquare e) _ _

end
end KSFull
