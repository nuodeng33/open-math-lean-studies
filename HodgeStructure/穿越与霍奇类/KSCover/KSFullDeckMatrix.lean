import KSFullDeckSystem

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal KSCov

variable {J : Type} [Fintype J] [DecidableEq J]

theorem byEntries (F : V → PairBox J ℂ)
    (h : ∀ i j, nice (fun z => F z i j)) : reg F := by
  have e : F = fun z => ∑ i, ∑ j, Matrix.single i j (F z i j) :=
    funext fun z => Matrix.matrix_eq_sum_single _
  rw [e]
  exact sumReg (fun i z => ∑ j, Matrix.single i j (F z i j))
    (fun i => sumReg (fun j z => Matrix.single i j (F z i j))
      (fun j => post (scalarReg (h i j)) (Matrix.singleLinearMap ℂ i j)))

def cellValue (i j : J) : PairBox J ℂ →ₗ[ℂ] ℂ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype J] [DecidableEq J] in
theorem entries {F : V → PairBox J ℂ} (h : reg F) (i j : J) :
    nice (fun z => F z i j) := h (cellValue i j)

theorem mult {F H : V → PairBox J ℂ} (u : reg F) (t : reg H) :
    reg (fun z => F z * H z) := by
  apply byEntries
  intro i j
  simp only [Matrix.mul_apply]
  exact nice.sum (fun k z => F z i k * H z k j) fun k => (entries u i k).mul (entries t k j)

open scoped Kronecker

theorem tensor {F H : V → PairBox J ℂ} (u : reg F) (t : reg H) :
    reg (fun z => F z ⊗ₖ H z) := by
  apply byEntries
  intro i j
  exact (entries u i.1 j.1).mul (entries t i.2 j.2)

theorem outer {F H : V → PairBox J ℂ} (u : reg F) (t : reg H) :
    reg (fun z => KSLocal.outer (F z) (H z)) :=
  post (tensor u t) (Change.flatten (I:=J)).symm.toLinearMap

theorem observed (F : V → R2) (h : ContDiff ℂ ω (fun z => op (F z))) : reg F := by
  apply byEntries
  intro i j
  have e := contDiff_pi.mp
    (h.clm_apply (contDiff_const (c:=Pi.single j (1:ℂ)))) i
  simpa only [opEval,Matrix.mulVec_single_one,Matrix.col_apply]
    using nice.fromHol e

end
end KSDeck