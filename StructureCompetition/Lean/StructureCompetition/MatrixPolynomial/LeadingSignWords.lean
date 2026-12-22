module

public import StructureCompetition.MatrixPolynomial.LeadingSignOrder
public import StructureCompetition.MatrixPolynomial.LeadingSignTransport

/-!
# Components in increasing output order for either sign

The component equivalence preserves input matrices. The resulting
word is read from the original scalar polynomial, and its closed
output obeys (2) in the original output coordinates.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace StructureCompetition.MatrixPolynomial.OddRealPoly

open Set

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (P : OddRealPoly)

def moveComponent {X : Type*} [TopologicalSpace X] {S T : Set X}
    (h : S = T) : ConnectedComponents S ≃ ConnectedComponents T :=
  Equiv.cast (congrArg (fun U : Set X => ConnectedComponents U) h)

private lemma moveComponent_mem {X : Type*} [TopologicalSpace X] {S T : Set X}
    (h : S = T) (c : ConnectedComponents S) (x : X) :
    (∃ hx : x ∈ T, ConnectedComponents.mk ⟨x,hx⟩ = moveComponent h c) ↔
    (∃ hx : x ∈ S, ConnectedComponents.mk ⟨x,hx⟩ = c) := by
  subst T
  rfl

noncomputable def normalizeComponents :
    ConnectedComponents (robustLocus (P.evaluate (𝕜 := 𝕜) (n := n))) ≃
      ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P.positive)) :=
  moveComponent P.robust_evaluate

lemma component_input (c : ConnectedComponents (robustLocus (P.evaluate (𝕜 := 𝕜) (n := n)))) :
    componentSet (matPoly P.positive) (P.normalizeComponents c) = componentSet P.evaluate c :=
  Set.ext (moveComponent_mem P.robust_evaluate c)

noncomputable def word (c : ConnectedComponents (robustLocus (P.evaluate (𝕜 := 𝕜) (n := n)))) :
    Fin n → P.Letter :=
  componentWord P.positive (P.normalizeComponents c) ∘ P.position

theorem word_spec (c : ConnectedComponents (robustLocus (P.evaluate (𝕜 := 𝕜) (n := n))))
    {A : HermitianMat 𝕜 n} (hA : A ∈ componentSet P.evaluate c) (i : Fin n) :
    ∃ m : Fin n, P.p.eval (A.sortedEig m) = (P.evaluate A).sortedEig i ∧
      A.sortedEig m ∈ P.positive.openInterval (P.word c i) := by
  rw [← P.component_input] at hA
  obtain ⟨hr,he⟩ := hA
  have ho : IsSpectralOpen P.positive A := (robustLocus_matPoly_eq P.positive).subset hr
  obtain ⟨m,hm,hk⟩ := outputWord_spec P.positive ho (P.position i)
  refine ⟨m,?_,?_⟩
  · rw [evaluate,Function.comp_apply,P.matrixSign_sorted,P.eval_eq,hm]
  · rw [word,Function.comp_apply,← he,componentWord_mk]
    exact hk

theorem word_feasible (c : ConnectedComponents (robustLocus (P.evaluate (𝕜 := 𝕜) (n := n)))) :
    P.feasible (P.word c) :=
  (P.feasible_iff _).mpr (isFeasibleWord_componentWord P.positive _)

theorem word_bijective :
    Function.Bijective (fun c : ConnectedComponents (robustLocus (P.evaluate (𝕜 := 𝕜) (n := n))) =>
      (⟨P.word c,P.word_feasible c⟩ : {w : Fin n → P.Letter // P.feasible w})) := by
  constructor
  · intro a b hab
    have hw : P.word a = P.word b := congrArg Subtype.val hab
    apply P.normalizeComponents.injective
    apply (componentWord_bijective P.positive).1
    apply Subtype.ext
    funext i
    have h := congrFun hw (P.position i)
    rw [word,word,Function.comp_apply,Function.comp_apply,P.position_twice] at h
    exact h
  · rintro ⟨w,hw⟩
    have hf : IsFeasibleWord P.positive (w ∘ P.position) :=
      (P.feasible_iff _).mp (by
        rw [show (w ∘ P.position) ∘ P.position = w by
          funext i; simp only [Function.comp_apply,P.position_twice]]
        exact hw)
    obtain ⟨c,hc⟩ := (componentWord_bijective (𝕜 := 𝕜) P.positive).2 ⟨_,hf⟩
    have he : componentWord P.positive c = w ∘ P.position := congrArg Subtype.val hc
    refine ⟨P.normalizeComponents.symm c,Subtype.ext ?_⟩
    change P.word _ = w
    rw [word,Equiv.apply_symm_apply,he]
    funext i
    simp only [Function.comp_apply,P.position_twice]

/-- Equation (2), with sorted eigenvalues of the actual target and
the closures of the actual images of its assigned input branches. -/
theorem closed_output (c : ConnectedComponents (robustLocus (P.evaluate (𝕜 := 𝕜) (n := n)))) :
    closure (P.evaluate '' componentSet P.evaluate c) =
      {Y : HermitianMat 𝕜 n | ∀ i, Y.sortedEig i ∈ P.branchClosure (P.word c i)} := by
  rw [← P.component_input]
  change closure ((P.matrixSign ∘ matPoly P.positive) ''
    componentSet (matPoly P.positive) (P.normalizeComponents c)) = _
  rw [Set.image_comp]
  have he (S : Set (HermitianMat 𝕜 n)) :
      closure (P.matrixSign '' S) = P.matrixSign '' closure S :=
    (P.matrixSign.toHomeomorph.image_closure _).symm
  rw [he,closedOutput_component_eq]
  ext Y
  obtain ⟨Z,rfl⟩ := P.matrixSign.surjective Y
  rw [P.matrixSign.injective.mem_set_image]
  simp only [Set.mem_ofPred_eq,P.matrixSign_sorted,P.branchClosure_eq,word,
    Function.comp_apply,P.scalarSign.injective.mem_set_image]
  exact P.position.surjective.forall

end StructureCompetition.MatrixPolynomial.OddRealPoly
