import KSFullConeRowsFamily

namespace KSConeRows
open Filter Topology KSLocalMove KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
variable {M I : Type} [AddCommGroup M] [Module ℂ M]
    {p : V} {A : Weight M} {D : V → I → M →+ M}

variable (F : Family p A D)

def sum (z : V) := KSLane.total (factors F z)

theorem atSum (z : V) (x : I →₀ M) (i : I) :
    sum F z x i=F.L z i (x i) := KSCrop.atIndex _ _ _

theorem finite {z : V} {f : V → I →₀ M}
    (s : ∀ i (g : V → M), FiniteAt z g → FiniteAt z (fun w => factors F w i (g w)))
    (h : FiniteAt z f) : FiniteAt z (fun w => sum F w (f w)) := by
  obtain ⟨⟨t,q⟩,a⟩ := components.mp h
  refine components.mpr ⟨⟨t,?_⟩,?_⟩
  · filter_upwards [q] with w r i hi
    rw [atSum,r i hi,map_zero]
  intro i
  simp only [atSum]
  exact s i _ (a i)

include F in
theorem summed : contracts p (simple (I →₀ M)) (KSLevel.total (fun _ => A))
    (fun z => KSLane.total (D z)) := by
  refine ⟨sum F,⟨?_,?_⟩,?_⟩
  · intro z r x
    apply Finsupp.ext
    intro i
    rw [smul_apply,atSum,atSum,smul_apply,map_smul]
  · intro n f q
    filter_upwards [q,regular F] with z h u
    refine ⟨?_,finite F u h.2⟩
    intro i
    rw [atSum]
    exact F.grade _ _ _ _ (h.1 i)
  filter_upwards [F.identity] with z s x
  apply Finsupp.ext
  intro i
  rw [add_apply,KSCrop.atIndex,atSum,atSum,KSCrop.atIndex]
  exact s i (x i)

end
end KSConeRows