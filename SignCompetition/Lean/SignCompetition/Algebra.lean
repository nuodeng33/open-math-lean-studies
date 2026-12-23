module

public import SignCompetition.Ambient
public import StructureCompetition.RealProjection.Maps

/-! The MF-01 compiler is a polynomial map in the precise sense used by
the semialgebraic versions of INTRINSIC and STABLE-CORE. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.RealProjection

namespace SignCompetition

theorem poly_eval {ι : Type*} (p : MvPolynomial ι ℝ) :
    IsPoly (fun z => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact .const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((PMap.proj i).scalar)

theorem poly_coeff (m j : ℕ) : IsPoly (fun z => (program m z).coeff j) := by
  simp_rw [program_coeff]
  exact poly_eval _

theorem poly_output (m : ℕ) (a : ℝ) : PMap (finiteOutput m a) :=
  PMap.sum Finset.univ
    (z := fun (i : Fin (2^m+1)) z => (program m z).coeff i.val • atom m a i)
    fun i _ => PMap.smul (poly_coeff m i.val) (PMap.const _)

end SignCompetition
