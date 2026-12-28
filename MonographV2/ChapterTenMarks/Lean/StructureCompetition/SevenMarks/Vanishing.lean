module

public import StructureCompetition.SevenMarks.Vertical

/-! SEVEN-MARK-BOUND-CHECK. An incidence residual vanishes to first order along every vertical kernel direction. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def Vanishes (f : ℝ → Six) : Prop := f 0 = 0 ∧ HasDerivAt f 0 0

theorem Vanishes.smul {c : ℝ → ℝ} {f : ℝ → Six}
    (h : Vanishes f) (hc : DifferentiableAt ℝ c 0) :
    Vanishes (fun t => c t • f t) := by
  refine ⟨by simp [h.1],?_⟩
  simpa only [h.1,smul_zero,add_zero] using! hc.hasDerivAt.smul h.2

theorem Vanishes.sub {f g : ℝ → Six} (h : Vanishes f) (k : Vanishes g) :
    Vanishes (fun t => f t-g t) := by
  exact ⟨by simp [h.1,k.1],by simpa using! h.2.sub k.2⟩

def stationary (y : Curve) (m : Marking) (v : Point) :=
  Vanishes (fun t => y.defect (side m) (straight (loc m) v t))

theorem stationary_zero {y : Curve} {m : Marking} (h : m ∈ y.markings) :
    stationary y m 0 := by
  simp only [stationary,straight,smul_zero,add_zero,Curve.at_center h]
  exact ⟨rfl,hasDerivAt_const _ _⟩

theorem regular_of_trivial {y : Curve} {m : Marking} (hm : m ∈ y.markings)
    (kernel : ∀ v, stationary y m v → v = 0) : y.regular m.1 m.2 := by
  have quadratic (x : Six) : HasDerivAt (fun t : ℝ => t^2 • x) 0 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).smul_const x
  have cubic (x : Six) : HasDerivAt (fun t : ℝ => t^3 • x) 0 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 3).smul_const x
  rcases m with ⟨_|p,z⟩
  · intro ρ d he
    apply delta_zero (ρ:=ρ) (d:=d)
    apply kernel
    refine ⟨by simpa [straight] using Curve.at_center hm,?_⟩
    change HasDerivAt (fun t => y.defect true (straight (loc (none,z)) (delta ρ d) t)) 0 0
    simp_rw [reciprocal_path he]
    simpa only [add_zero] using!
      ((quadratic (ρ • tangent y.axes d z)).const_add
        (y.defect true (loc (none,z)))).add (cubic (ρ • Q y.axes d))
  intro ρ d he
  apply delta_zero (ρ:=ρ) (d:=d)
  apply kernel
  refine ⟨by simpa [straight] using Curve.at_center hm,?_⟩
  change HasDerivAt (fun t => y.defect false (straight (loc (some p,z)) (delta ρ d) t)) 0 0
  simp_rw [finite_path he]
  exact (quadratic _).const_add _

end
end StructureCompetition.SevenMarks
