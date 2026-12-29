import ProbeTriple
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
namespace ThreeTests
open Matrix Set
open scoped Matrix.Norms.Elementwise
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hidden (ι : Type*) : Submodule ℝ (Sq ι) where
  carrier := {Y | ∀ i j, Y i j = Y j i}
  zero_mem' := by simp
  add_mem' := by
    intro Y Z h k i j
    simp only [Matrix.add_apply,h i j,k i j]
  smul_mem' := by
    intro r Y h i j
    simp only [Matrix.smul_apply,h i j]

abbrev exposed (ι : Type*) := ((hidden ι : Set (Sq ι))ᶜ : Set (Sq ι))
abbrev cone (ι : Type*) := {A : Sq ι | A.PosDef}

omit [Fintype ι] [DecidableEq ι] in
theorem exposedOpen : IsOpen (exposed ι) := by
  rw [exposed,isOpen_compl_iff]
  have h : (hidden ι : Set (Sq ι)) = ⋂ i, ⋂ j, {Y : Sq ι | Y i j = Y j i} := by
    ext y
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    rfl
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (by fun_prop) (by fun_prop)

omit [Fintype ι] [DecidableEq ι] in
def slot (a b : ι) : Sq ι →ₗ[ℝ] ℂ where
  toFun Y := Y a b - Y b a
  map_add' := by intro x y; simp; abel
  map_smul' := by intro r y; simp [smul_sub]

theorem exposedConnected {a b : ι} (hab : a ≠ b) :
    IsConnected (exposed ι) := by
  have h : hidden ι ≤ LinearMap.ker (slot a b) := by
    intro x hx
    exact sub_eq_zero.mpr (hx a b)
  let f := (hidden ι).liftQ (slot a b) h
  have hf : Function.Surjective f := by
    intro z
    refine ⟨Submodule.Quotient.mk (Matrix.single a b z),?_⟩
    dsimp [f]
    simp [slot,hab]
  apply isConnected_compl_of_one_lt_codim
  apply Module.one_lt_rank_of_one_lt_finrank
  exact lt_of_lt_of_le (by rw [Complex.finrank_real_complex]; decide)
    (LinearMap.finrank_le_finrank_of_surjective hf)

omit [Fintype ι] in
theorem coneConnected : IsConnected (cone ι) := by
  have cv : Convex ℝ (cone ι) := by
    intro x hx y hy a b ha hb h
    by_cases he : a = 0
    · have hb1 : b = 1 := by simpa [he] using h
      simpa [he,hb1] using hy
    exact (Matrix.PosDef.smul hx (lt_of_le_of_ne ha (Ne.symm he))).add_posSemidef
       (Matrix.PosSemidef.smul (Matrix.PosDef.posSemidef hy) hb)
  exact cv.isConnected ⟨1, Matrix.PosDef.one⟩

end ThreeTests
