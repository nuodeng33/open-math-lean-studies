import KSFullCSSmooth

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

variable {A B : Forms N}

def primitive (a : smooth A) (b : smooth B) : V → Flat C 3 :=
  (1/6:ℝ) • (triForm (A-B) a +
     (4:ℝ) • triForm (A-B) (show smooth (midpoint A B) from a.mid b) +
     triForm (A-B) b)

theorem smoothPrimitive (a : smooth A) (b : smooth B) :
    ContDiff ℝ ∞ (primitive a b) :=
  contDiff_const.smul (((a.triForm (a.sub b)).add
    (contDiff_const.smul ((a.mid b).triForm (a.sub b)))).add (b.triForm (a.sub b)))

theorem exactChange (a : smooth A) (b : smooth B) (x : V) (v : Fin 4 → V) :
    extDeriv (primitive a b) x v =
      half A x (v 0) (v 1) (v 2) (v 3) - half B x (v 0) (v 1) (v 2) (v 3) := by
  have g : smooth (midpoint A B) := a.mid b
  have k := a.sub b
  have x₁ := (a.triForm k).differentiable (by simp) x
  have x₂ := ((g.triForm k).differentiable (by simp) x).const_smul (4:ℝ)
  have x₃ := (b.triForm k).differentiable (by simp) x
  rw [primitive,extDeriv_smul,extDeriv_add (x₁.add x₂) x₃,extDeriv_add x₁ x₂,extDeriv_smul]
  simp only [smul_apply,add_apply,
    smul_eq_mul,derivative _ k]
  rw [←simpsonEdges a b]
  ring

end
end KSChern
