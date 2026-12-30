import KSFullRatOverlap

namespace KSGram
open KSFull KSClifford KSTorus Finset
open scoped Matrix
noncomputable section

def upper (Z : KSFull.Mat) : KSFull.Mat := Matrix.of fun i j => if i < j then Z i j else 0

def cup (Z : KSFull.Mat) (a b : Lattice) : ℤ := a ⬝ᵥ (upper Z *ᵥ b)

theorem intEntry (Z : KSFull.Mat) (i j : C) : overR Z i j = (Z i j:ℝ) := by
  change ((Z i j:ℚ):ℝ) = _
  simp

theorem upperDiff {Z : KSFull.Mat} (h : (overR Z)ᵀ = -overR Z) :
    upper Z - (upper Z)ᵀ = Z := by
  ext i j
  have e : (Z j i:ℝ) = -(Z i j:ℝ) := by
    have z : overR Z j i = -overR Z i j := congrFun (congrFun h i) j
    rwa [intEntry,intEntry] at z
  have k : Z j i = -Z i j := by exact_mod_cast e
  simp only [upper,Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply]
  rcases lt_trichotomy i j with p|p|p
  · simp [p,p.not_gt]
  · subst j
    simp [eq_zero_of_neg_eq k.symm]
  simp [p,p.not_gt,k]

theorem cupExpand (Z : KSFull.Mat) (a b : Lattice) :
    cup Z (a+b) (a+b) = cup Z a a + cup Z a b + cup Z b a + cup Z b b := by
  rw [cup,cup,cup,cup,cup,Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add]
  ring

theorem cupPair {Z : KSFull.Mat} (h : (overR Z)ᵀ = -overR Z) (a b : Lattice) :
    read₂ (overR Z) (lattice a) (lattice b) = ((cup Z a b-cup Z b a : ℤ):ℝ) := by
  have e : cup Z a b - cup Z b a = a ⬝ᵥ (Z *ᵥ b) := by
    rw [cup,cup,Matrix.dotProduct_mulVec b,←Matrix.mulVec_transpose,
      dotProduct_comm _ (a : Lattice),←dotProduct_sub,←Matrix.sub_mulVec,upperDiff h]
  rw [e]
  exact integralValue Z a b

theorem cupOnUnit {Z : KSFull.Mat} (h : (overR Z)ᵀ = -overR Z) (i j : C) :
    cup Z (unitCoord i) (unitCoord j) - cup Z (unitCoord j) (unitCoord i) = Z i j := by
  have e := cupPair h (unitCoord i) (unitCoord j)
  rw [show read₂ (overR Z) (lattice (unitCoord i)) (lattice (unitCoord j)) =
     overR Z i j by simp [read₂,Matrix.mulVec,lattice,unitCoord,dotProduct],intEntry] at e
  exact_mod_cast e.symm

end
end KSGram
