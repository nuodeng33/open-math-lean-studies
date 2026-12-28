module

public import ARealIndexLocal.TransitionMatrix
public import ARealIndexLocal.MapLocalIndex

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Filter Topology Set unitInterval
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def transpose2 (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
  lin2 (m11 L) (m21 L) (m12 L) (m22 L)

theorem lin2_basis (a b c d : ℝ) :
    lin2 a b c d = a • lin2 1 0 0 0+b • lin2 0 1 0 0+c • lin2 0 0 1 0+d • lin2 0 0 0 1 := by
  apply ContinuousLinearMap.ext
  intro v
  ext <;> simp [lin2_apply]

theorem transpose_differentiable (L : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (p : ℝ × ℝ)
    (hL : DifferentiableAt ℝ L p) : DifferentiableAt ℝ (fun q => transpose2 (L q)) p := by
  have h1 := hL.clm_apply (differentiableAt_const (c:=((1,0):ℝ × ℝ)))
  have h2 := hL.clm_apply (differentiableAt_const (c:=((0,1):ℝ × ℝ)))
  have he : (fun q => transpose2 (L q)) = fun q =>
    (L q (1,0)).1 • lin2 1 0 0 0+(L q (1,0)).2 • lin2 0 1 0 0+
    (L q (0,1)).1 • lin2 0 0 1 0+(L q (0,1)).2 • lin2 0 0 0 1 := by
    funext q; exact lin2_basis _ _ _ _
  rw [he]
  exact (((h1.fst.smul (differentiableAt_const _)).add (h1.snd.smul (differentiableAt_const _))).add
    (h2.fst.smul (differentiableAt_const _))).add (h2.snd.smul (differentiableAt_const _))

theorem pullback_grad_value (F : (ℝ × ℝ) → ℝ × ℝ) (G : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G (F p)) :
    planeField (G ∘ F) p=transpose2 (fderiv ℝ F p) (planeField G (F p)) := by
  have h := hG.hasFDerivAt.comp p hF.hasFDerivAt
  rw [planeField,h.fderiv,transpose2,lin2_apply]
  change ((fderiv ℝ G (F p)) (fderiv ℝ F p (1,0)),(fderiv ℝ G (F p)) (fderiv ℝ F p (0,1)))=_
  rw [linear_pairing (fderiv ℝ G (F p)) (fderiv ℝ F p (1,0)),linear_pairing (fderiv ℝ G (F p)) (fderiv ℝ F p (0,1))]
  rfl

/-- A truly nonsingular Hessian is preserved by the actual coordinate
    gradient pullback, including the nonlinear transition terms at a zero. -/
theorem local_pullback_index (F W : (ℝ × ℝ) → ℝ × ℝ) (p : ℝ × ℝ)
    (a b c d e f g h : ℝ)
    (hF : HasFDerivAt F (lin2 a b c d) p)
    (hF2 : ContDiffAt ℝ 2 F p) (hJ : det2 a b c d≠0)
    (hW : HasFDerivAt W (lin2 e f g h) (F p)) (hH : det2 e f g h≠0) (hz : W (F p)=0)
    (V : (ℝ × ℝ) → ℝ × ℝ) (heq : V =ᶠ[𝓝 p] (fun q => transpose2 (fderiv ℝ F q) (W (F q))))
    (ρ : ℝ) (hρ : 0<ρ) (hcont : ∀ q, ‖q-p‖<ρ → ContinuousAt V q) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<δ →
      ∃ (hc : Continuous (localMapVector V p r))
        (hn : ∀ t, localMapVector V p r t≠0),
        loopWinding (pairLoop (localMapVector V p r) hc hn (localMapVector_closed V p r)) =
          (if 0<det2 e f g h then 1 else -1) := by
  have ht : transpose2 (fderiv ℝ F p)=lin2 a c b d := by
    rw [hF.fderiv]; simp [transpose2,m11,m12,m21,m22,lin2_apply]
  have hdif : DifferentiableAt ℝ (fun q => fderiv ℝ F q) p :=
    (hF2.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have H := pulled_derivative W F (fun q => transpose2 (fderiv ℝ F q)) p
    a b c d e f g h hW hF (transpose_differentiable _ p hdif) ht hz
  have hV := H.congr_of_eventuallyEq heq
  have hzV : V p=0 := by
    rw [heq.self_of_nhds]
    change transpose2 (fderiv ℝ F p) (W (F p))=0
    rw [hz,map_zero]
  let A := a*(e*a+f*c)+c*(g*a+h*c)
  let B := a*(e*b+f*d)+c*(g*b+h*d)
  let C := b*(e*a+f*c)+d*(g*a+h*c)
  let D := b*(e*b+f*d)+d*(g*b+h*d)
  have hD : det2 A B C D≠0 := by
    rw [det2_congr]
    exact mul_ne_zero (pow_ne_zero _ hJ) hH
  obtain ⟨δ,hδ,HH⟩ := local_map_winding V p A B C D hD hzV hV ρ hρ hcont
  refine ⟨δ,hδ,?_⟩
  intro r hr hrs
  obtain ⟨hc,hn,hw⟩ := HH r hr hrs
  refine ⟨hc,hn,?_⟩
  rw [hw]
  have hsg : 0<det2 A B C D ↔ 0<det2 e f g h := det2_congr_sign a b c d e f g h hJ
  simp only [hsg]

end
end MultiplicationBudget.ARealIndexLocal
