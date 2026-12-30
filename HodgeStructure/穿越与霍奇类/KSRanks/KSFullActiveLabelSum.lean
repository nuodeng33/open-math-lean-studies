import KSFullActiveLabelProduct

namespace KSActiveLabel
open Filter Topology KSRegular KSLocalMove KSPartial
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open scoped Classical
variable {I M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {D : V → I → M →+ M} {p : V} {c : I}

variable (F : Family p A D c)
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


def selected : Retract p (simple (I →₀ M)) (KSLevel.total (fun _ => A))
    (fun z => KSLane.total (D z)) (simple M) A (fun z => D z c) where
  π := evaluate c
  ι := Finsupp.singleAddHom c
  H := sum F
  forward := ⟨fixed _ (fun _ _ => rfl),
    fun _ => ⟨fun _ _ => rfl,fun n _ h => by rw [add_zero]; exact h c⟩⟩
  backward := ⟨fixed _ (fun r x => (Finsupp.smul_single r c x).symm),
    fun _ => KSLevel.select (fun _ => A) c⟩
  split x := Finsupp.single_eq_same
  pro z x := KSCrop.atIndex _ _ _
  sec z x := KSLane.totalAt _ _ _
  homotopy := by
    refine ⟨?_,?_⟩
    · intro z r x
      apply Finsupp.ext
      intro i
      rw [smul_apply,atSum,atSum,smul_apply,map_smul]
    intro n f q
    filter_upwards [q,regular F] with z h u
    refine ⟨?_,finite F u h.2⟩
    intro i
    rw [atSum]
    exact F.grade _ _ _ _ (h.1 i)
  cone := by
    filter_upwards [F.identity] with z h x
    apply Finsupp.ext
    intro i
    rw [add_apply,KSCrop.atIndex,atSum,atSum,KSCrop.atIndex,sub_apply]
    change _=x i - Finsupp.single c (x c) i
    rw [h i (x i)]
    by_cases t : i=c
    · subst i
      rw [Finsupp.single_eq_same,ite_eq_left rfl]
    rw [Finsupp.single_eq_of_ne t,ite_eq_right t]

end
end KSActiveLabel