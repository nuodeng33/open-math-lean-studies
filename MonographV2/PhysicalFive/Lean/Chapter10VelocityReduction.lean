module

public import Chapter10ResidueSolve
public import Chapter10VelocityLinear
public import Chapter10VelocityTest

/-! Specialization of the four real speeds by a single ordered pair of
residues. The true solve contains two powers of the ordered gap, and the
shape differentiation uses one of these powers. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section

open Matrix

theorem reduced_velocity {k p q : ℝ} {a b c : K} {x : Vec} {v : Shape} {s : Fin 4 → K}
    (hl : p < q) (hn : b ≠ c) (hk : FRed k a) (hp : FRed p b) (hq : FRed q c)
    (hr : (Jmod a b c).det ≠ 0)
    (hx : (Jreal k p q).mulVec x = (q-p)^2 • nil ray)
    (hv : Matrix.mulVec (shapeJac (markRecord k p q)) x = (q-p) • v)
    (test : pairTest a b c s) (i : Fin 4) : FRed (v i) (s i) := by
  obtain ⟨u, hu, hs⟩ := test
  rw [ray_nil] at hx
  have hgap := hq.sub hp
  have hu' : (Jmod a b c).mulVec ((c-b)^2 • u) = (c-b)^2 • Pi.single 15 (1 : K) := by
    rw [Matrix.mulVec_smul, hu]
  have he (j : Fin 39) :
      FRed (((q-p)^2 • (Pi.single 15 1 : Vec)) j)
        (((c-b)^2 • (Pi.single 15 1 : Fin 39 → K)) j) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    apply (hgap.pow 2).mul
    by_cases hj : j = 15
    · subst j
      rw [Pi.single_eq_same, Pi.single_eq_same]
      exact FRed.one
    rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    exact FRed.zero
  have huRed := FRed.solve (all_entries hk hp hq) he hr hx hu'
  have hy : FRed ((Matrix.mulVec (shapeJac (markRecord k p q)) x) i)
      (shapeMod a b c i ⬝ᵥ ((c-b)^2 • u)) :=
    FRed.sum (fun j => (shape_entries hk hp hq i j).mul (huRed j))
  rw [hv, Pi.smul_apply, smul_eq_mul, dotProduct_smul, smul_eq_mul] at hy
  have nz := sub_ne_zero.mpr hn.symm
  have h := hy.div hgap nz
  rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hl.ne'), sq, mul_assoc,
    mul_div_cancel_left₀ _ nz, hs] at h
  exact h

#print axioms reduced_velocity
end
end StructureCompetition.Physical45.Radial.FiveReduction
