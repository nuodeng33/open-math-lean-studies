import KSFullPolarized
import KSFinalOmega

namespace KSShear
open KSClifford KSFinal Finset
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

def unitC (K : Type*) [Field K] : (A K)ˣ where
  val := C K
  inv := -C K
  val_inv := by rw [mul_neg,(validC K).2,neg_neg]
  inv_val := by rw [neg_mul,(validC K).2,neg_neg]

def three (t : K) : KSFinal.Family K (Fin 3) (A K) where
  E := (triple t).E
  ν := (triple t).ν
  nz := (triple t).nz
  sq := (triple t).sq
  anti := (triple t).anti

theorem adjoint (t : K) (i : Fin 3) :
    ((three t).E i)ᵀ * (unitC K).val = (unitC K).val * (three t).E i := by
  have h := ((triple t).adjoint _).mp ((triple t).goodE i)
  change ((three t).E i)ᵀ * (-(unitC K).val) = (-(unitC K).val) * (three t).E i at h
  rw [mul_neg,neg_mul,neg_inj] at h
  exact h

theorem forms (t : K) (i j k l : Fin 4) :
    Forms.packet (three t) (unitC K) i j k l =
       sq4 (C K * X K) i j k l + sq4 (C K * Y t) i j k l +
       sq4 (C K * Z t) i j k l := by
  rw [Forms.packet,Fin.sum_univ_three]
  simp [unitC,three,triple,threeAxis,Forms.halfWedge,sq4]

theorem forms_constant (t : K) :
    Forms.packet (three t) (unitC K) = Forms.packet (three (0:K)) (unitC K) := by
  funext i j k l
  rw [forms,forms,cup_lower,zLower]

theorem zTrace (t : K) : (Z t * Y (0:K)).trace = -(2*t) := by
  simp [Z,Y,Matrix.trace,Fin.sum_univ_four]
  ring

theorem triDistinct (s t : K) (h : ∃ v : Fin 3 → K, Y s = ∑ i, v i • (three t).E i) :
    s = t := by
  obtain ⟨v,e⟩ := h
  rw [Fin.sum_univ_three] at e
  change Y s = v 0 • X K + v 1 • Y t + v 2 • Z t at e
  have a := congrFun (congrFun e 1) 3
  have b := congrFun (congrFun e 1) 2
  have c := congrFun (congrFun e 0) 3
  simp [X,Y,Z] at a b c
  rw [←a] at c
  grind

def query (t : K) : K :=
   (three t).proj (Forms.tr K (Fin 4)) (Y (0:K)) 0 3

variable [CharZero K]

theorem response (t : K) : query t = t/2 := by
  have h : Forms.tr K (Fin 4) (1:A K) = 4 := by
    change Matrix.trace (1:A K) = _
    rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  rw [query,Family.proj_val,Fin.sum_univ_three]
  change (((1 * Forms.tr K (Fin 4) 1)⁻¹ * (X K * Y 0).trace) • X K +
        ((1 * Forms.tr K (Fin 4) 1)⁻¹ * (Y t * Y 0).trace) • Y t +
        ((1 * Forms.tr K (Fin 4) 1)⁻¹ * (Z t * Y 0).trace) • Z t) 0 3 = _
  rw [h,crossTrace,traceFour,zTrace]
  simp [X,Y,Z]
  ring

/-- Every displayed input to the estimator is constant. It can even
read both conventions for the four-form, and the positive duality.
The complex structure itself is allowed to vary. -/
abbrev Predictor (K : Type*) [Field K] :=
  (A K)ˣ → A K → (Fin 3 → K) → Tensor K (Fin 4) → Tensor K (Fin 4) → K

def forecast (f : Predictor K) (t : K) :=
  f (unitC K) (polar K) (three t).ν (triple t).omega (Forms.packet (three t) (unitC K))

theorem allErrors (f : Predictor K) (b : K) : ∃ t : K, query t - forecast f t = b := by
  have hc (t : K) : forecast f t = forecast f 0 := by
    rw [forecast,forecast,tripleConstant,forms_constant]
    rfl
  refine ⟨2*(b+forecast f 0),?_⟩
  rw [response,hc (2*(b+forecast f 0))]
  ring

theorem polarizedUnbounded [LinearOrder K] [IsStrictOrderedRing K]
    (f : Predictor K) (b : K) :
    ∃ t : K, J t * J t = -1 ∧ (J t * polar K)ᵀ = J t * polar K ∧
      (∀ v : Fin 4 → K, v ≠ 0 → 0 < v ⬝ᵥ ((J t * polar K) *ᵥ v)) ∧
      (∀ i, ((three t).E i)ᵀ * (unitC K).val = (unitC K).val * (three t).E i) ∧
      Forms.packet (three t) (unitC K) = Forms.packet (three (0:K)) (unitC K) ∧
      (triple t).omega = (triple (0:K)).omega ∧
      b < |query t - forecast f t| := by
  obtain ⟨t,h⟩ := allErrors f (b+1)
  refine ⟨t,jSquare t,?_,isPositive t,adjoint t,forms_constant t,tripleConstant t,?_⟩
  · rw [positiveMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [h]
    exact lt_of_lt_of_le (lt_add_one b) (le_abs_self _)

end
end KSShear
