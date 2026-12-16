import ParityAlternation
import MaskedDerivative

/-! §1. Physical mixed-label Hessian on a frozen mask, at a=0.
    Active gates need not vanish. In particular the derivative of the
    scalar logistic factor is retained, unlike a null-row simplification. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Frozen
open Mixed Chamber Finset Filter
open scoped Topology RealInnerProductSpace

variable (η : ℝ) (M : Finset Site)

def K (M : Finset Site) : Pattern 1 Site := fun _ => M
def F := Smooth.batch (margin x label (K M)) (action x label (weight eps) η (K M))
def D (S : State) := fderiv ℝ (F η M) S
def B (S : State) (i : Site) := fderiv ℝ
  (Smooth.kick (margin x label (K M) i) (action x label (weight eps) η (K M) i)) S

theorem D_eq (S : State) :
    D η M S = ContinuousLinearMap.id ℝ _ + ∑ i : Site, B η M S i := by
  refine Eq.trans (Smooth.batch_deriv (margin_analytic x label (K M))
    (action x label (weight eps) η (K M)) S) ?_
  apply congrArg (ContinuousLinearMap.id ℝ State + ·)
  exact sum_congr rfl (fun _ _ => rfl)

def readL : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Hidden).comp
    (ContinuousLinearMap.proj (φ:=fun _ : Fin 1 => ℝ × Hidden) (R:=ℝ) (0:Fin 1))

theorem along {S : State} (h0 : a S = 0) {i : Site} (hi : i ∈ M) :
    fderiv ℝ (margin x label (K M) i) S =
      label i • (g (u S) i • readL) := by
  have e : margin x label (K M) i = fun V : State =>
      label i * (readL V * gate (V 0).2 (x i)) := by
    funext V
    rw [margin, Fin.sum_univ_one,if_pos (show i ∈ K M 0 from hi)]
    rfl
  rw [e,(((readL.hasFDerivAt (x:=S)).fun_mul
      (analytic_gate 0 (x i) S).differentiableAt.hasFDerivAt).const_mul (label i)).fderiv]
  rw [show readL S = 0 from h0,zero_smul,zero_add]
  rfl

theorem form {S : State} (h0 : a S = 0) (i : Site) (U V : State) :
    ⟪coords 1 (B η M S i U),coords 1 V⟫ =
      if i ∈ M then η * weight eps i * (label i *
        (a U * g (u V) i + a V * g (u U) i) / 2 - g (u S) i ^ 2 * a U * a V / 4)
      else 0 := by
  have hz : margin x label (K M) i S = 0 := by
    simp only [margin,Fin.sum_univ_one,show (S 0).1=0 from h0,zero_mul,ite_self,mul_zero]
  unfold B
  rw [(Smooth.kick_hasFDeriv (margin_analytic x label (K M) i S
    (Set.mem_univ _)).differentiableAt _).fderiv,hz,coords_inner,Fin.sum_univ_one]
  by_cases hi : i ∈ M
  · rw [if_pos hi,along M h0 hi]
    have he : i ∈ K M 0 := hi
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,Pi.add_apply,Pi.smul_apply,action_apply,
      if_pos he,Prod.smul_mk,smul_eq_mul,show readL U = a U from rfl]
    simp only [dotRow,Prod.fst_add,Prod.snd_add,show (S 0).1 = 0 from h0,g,gate,a,u,
      Smooth.residual,Smooth.slope,Real.exp_zero]
    simp only [label]
    split <;> ring
  · have he : i ∉ K M 0 := hi
    simp only [if_neg hi,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,Pi.add_apply,Pi.smul_apply,action_apply,
      if_neg he,smul_zero,zero_add,dotRow,Prod.fst_zero,Prod.snd_zero,zero_mul]

end MAIS.CoinLine.Parity.Frozen
