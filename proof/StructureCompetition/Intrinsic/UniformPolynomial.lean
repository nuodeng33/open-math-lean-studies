module

public import StructureCompetition.Intrinsic.Horner
public import Mathlib.Algebra.Polynomial.Inductions

/-! Separating the final variable gives a uniform exponent in all finite dimensions. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection SemiGeometry Polynomial
open scoped Polynomial
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def joinLast : (E × Chain n) × ℝ →ₗ[ℝ] E × Chain (n+1) where
  toFun z := (z.1.1,Fin.snoc (α := fun _ : Fin (n+1) => ℝ) z.1.2 z.2)
  map_add' x y := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i using Fin.lastCases <;> simp
  map_smul' a x := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i using Fin.lastCases <;> simp

lemma join_inverse (x : E × Chain (n+1)) :
    joinLast ((x.1,front x.2),last x.2) = x :=
  Prod.ext rfl (Fin.snoc_init_self x.2)

def plug (p : Param (E × Chain n)) (x : E × Chain (n+1)) :=
  value (point (x.1,front x.2)) (last x.2) p

lemma plug_step (p : Param (E × Chain n)) :
    plug p = fun x => last x.2 * plug p.divX x + (p.coeff 0).val (x.1,front x.2) := by
  funext x
  have eq := congrArg (fun q => plug q x) (X_mul_divX_add p)
  simp only [plug,value,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
    eval_add,eval_mul,eval_X,eval_C] at eq
  exact eq.symm

variable [FiniteDimensional ℝ E]

lemma continuous_plug (p : Param (E × Chain n)) : Continuous (plug p) :=
  (value_joint p).comp
    ((continuous_fst.prodMk (continuous_front.comp continuous_snd)).prodMk
      (continuous_last.comp continuous_snd))

theorem uniform_plug (ih : ∀ f : E × Chain n → ℝ, IsPoly f → Uniform f)
    (p : Param (E × Chain n)) : Uniform (plug p) := by
  by_cases he : p = 0
  · subst p
    exact ⟨1,one_pos,fun _ => Or.inl (fun _ => by simp [plug,value])⟩
  rw [plug_step]
  exact horner (uniform_plug ih p.divX) (ih _ (p.coeff 0).property) (continuous_plug _)
termination_by p.degree
decreasing_by exact degree_divX_lt he

theorem uniform_polynomial (f : E × Chain n → ℝ) (hf : IsPoly f) : Uniform f := by
  induction n with
  | zero => exact base_case f
  | succ n ih =>
    obtain ⟨p,hp⟩ := split_polynomial (hf.comp (PMap.linear joinLast))
    have eq : plug p = f := by
      funext x
      rw [plug,hp,join_inverse]
    rw [← eq]
    exact uniform_plug ih p

end PowerEstimate

end
end StructureCompetition.Intrinsic
