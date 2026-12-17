module

public import O5LieClosure
public import O5QuadraticAnalytic

@[expose] public section

/-! Polynomial coordinates for the exact desingularized quadratic O5
equation. No assertion about real trajectory lifting is included here. -/
open MAIS.Decay MAIS.SelectionRadial MvPolynomial
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

abbrev QuadCoord (I G : Type) := Fin 3 × I × G
abbrev QuadAxis (I G : Type) := Unit ⊕ (QuadCoord I G ⊕ ((G × G × G) ⊕ (G × G)))
abbrev QuadPoly (I G : Type) := MvPolynomial (QuadAxis I G) ℝ

def clockAxis : QuadAxis I G := .inl ()
def paramAxis (k : QuadCoord I G) : QuadAxis I G := .inr (.inl k)
def expAxis (a b c : G) : QuadAxis I G := .inr (.inr (.inl (a,b,c)))
def reciprocalAxis (a b : G) : QuadAxis I G := .inr (.inr (.inr (a,b)))

def parameterAt (p : Params I G) (k : QuadCoord I G) : ℝ :=
  if k.1 = 0 then p.1 k.2.1 k.2.2
  else if k.1 = 1 then p.2.1 k.2.1 k.2.2
  else p.2.2 k.2.1 k.2.2

def quadState (s : ℝ) (z : Params I G) : QuadAxis I G → ℝ
  | .inl _ => s
  | .inr (.inl k) => parameterAt z k
  | .inr (.inr (.inl (a,b,c))) => Real.exp (s^3 * quadraticLogits z a b c)
  | .inr (.inr (.inr (a,b))) => (∑ c, Real.exp (s^3 * quadraticLogits z a b c))⁻¹

def gatePoly (i : I) (a b : G) : QuadPoly I G :=
  X (paramAxis (0,i,a)) + X (paramAxis (1,i,b))

def quadraticRawPoly (a b c : G) : QuadPoly I G :=
  ∑ i, gatePoly i a b ^ 2 * X (paramAxis (2,i,c))

def quadraticDirectionalPoly (d : Params I G) (a b c : G) : QuadPoly I G :=
  ∑ i, (C (2*(d.1 i a+d.2.1 i b)) * gatePoly i a b * X (paramAxis (2,i,c)) +
    gatePoly i a b ^ 2 * C (d.2.2 i c))

def quadraticCenteredPoly (a b c : G) : QuadPoly I G :=
  quadraticRawPoly a b c - C (((Fintype.card G : ℝ))⁻¹) * ∑ j, quadraticRawPoly a b j

def dataPartialPoly (d : Params I G) : QuadPoly I G :=
  C (((Fintype.card G : ℝ)^2)⁻¹) * ∑ a, ∑ b,
    ((∑ c, X (expAxis a b c) * X (reciprocalAxis a b) * quadraticDirectionalPoly d a b c) -
      quadraticDirectionalPoly d a b (a*b))

def coordinateDirection (k : QuadCoord I G) : Params I G :=
  if k.1 = 0 then coordU k.2.1 k.2.2
  else if k.1 = 1 then coordV k.2.1 k.2.2
  else coordW k.2.1 k.2.2

def inverseParamPoly (rate : ℝ) (k : QuadCoord I G) : QuadPoly I G :=
  C ((2*rate)⁻¹) * dataPartialPoly (coordinateDirection k)

omit [Group G] [DecidableEq G] [DecidableEq I] in
theorem eval_gatePoly (s : ℝ) (z : Params I G) (i : I) (a b : G) :
    eval (quadState s z) (gatePoly i a b) = z.1 i a+z.2.1 i b := by
  simp [gatePoly,quadState,parameterAt,paramAxis]

theorem eval_quadraticRawPoly (s : ℝ) (z : Params I G) (a b c : G) :
    eval (quadState s z) (quadraticRawPoly (I:=I) a b c) = quadraticLogits z a b c := by
  simp [quadraticRawPoly,eval_gatePoly,quadState,paramAxis,parameterAt,quadraticLogits]

theorem eval_quadraticCenteredPoly (s : ℝ) (z : Params I G) (a b c : G) :
    eval (quadState s z) (quadraticCenteredPoly (I:=I) a b c) = quadraticCentered z a b c := by
  simp [quadraticCenteredPoly,eval_quadraticRawPoly,quadraticCentered,Decay.center,mean,div_eq_mul_inv,mul_comm]

theorem eval_quadraticDirectionalPoly (s : ℝ) (z d : Params I G) (a b c : G) :
    eval (quadState s z) (quadraticDirectionalPoly d a b c) = quadraticDLogits z d a b c := by
  simp only [quadraticDirectionalPoly,quadraticDLogits,map_sum,map_add,map_mul,map_pow,eval_C,
    eval_X,eval_gatePoly]
  apply Finset.sum_congr rfl
  intro i _
  simp [quadState,paramAxis,parameterAt] <;> ring_nf <;> simp

theorem eval_dataPartialPoly (s : ℝ) (z d : Params I G) :
    eval (quadState s z) (dataPartialPoly d) = quadraticScaledPartial (s,z) d := by
  simp only [dataPartialPoly,quadraticScaledPartial,tableMean,map_sum,map_sub,map_mul,eval_C,eval_X,
    eval_quadraticDirectionalPoly,softmaxQ,quadState,expAxis,reciprocalAxis,div_eq_mul_inv]
  rw [mul_comm]

theorem eval_inverseParamPoly (rate s : ℝ) (z : Params I G) (k : QuadCoord I G) :
    eval (quadState s z) (inverseParamPoly rate k) =
      parameterAt ((2*rate)⁻¹ • quadraticRegularField (s,z)) k := by
  simp only [inverseParamPoly,map_mul,eval_C,eval_dataPartialPoly]
  rcases k with ⟨j,i,a⟩
  fin_cases j <;> simp [parameterAt,coordinateDirection,quadraticRegularField,smul_eq_mul]

def quadraticDStatePoly (rate : ℝ) (a b c : G) : QuadPoly I G :=
  ∑ i, (C 2 * gatePoly i a b * (inverseParamPoly rate (0,i,a) + inverseParamPoly rate (1,i,b)) *
    X (paramAxis (2,i,c)) + gatePoly i a b ^ 2 * inverseParamPoly rate (2,i,c))

def expDerivativePoly (rate : ℝ) (a b c : G) : QuadPoly I G :=
  X (expAxis a b c) * (C 3 * X clockAxis ^ 2 * quadraticRawPoly a b c +
    X clockAxis ^ 3 * quadraticDStatePoly rate a b c)

def reciprocalDerivativePoly (rate : ℝ) (a b : G) : QuadPoly I G :=
  -(X (reciprocalAxis a b) ^ 2) * (∑ c, expDerivativePoly rate a b c)

def quadraticLiftField (rate : ℝ) : QuadAxis I G → QuadPoly I G
  | .inl _ => 1
  | .inr (.inl k) => inverseParamPoly rate k
  | .inr (.inr (.inl (a,b,c))) => expDerivativePoly rate a b c
  | .inr (.inr (.inr (a,b))) => reciprocalDerivativePoly rate a b

theorem eval_quadraticDStatePoly (rate s : ℝ) (z : Params I G) (a b c : G) :
    eval (quadState s z) (quadraticDStatePoly (I:=I) rate a b c) =
      quadraticDLogits z ((2*rate)⁻¹ • quadraticRegularField (s,z)) a b c := by
  simp only [quadraticDStatePoly,quadraticDLogits,map_sum,map_add,map_mul,map_pow,eval_C,
    eval_X,eval_gatePoly,eval_inverseParamPoly]
  apply Finset.sum_congr rfl
  intro i _
  simp [quadState,paramAxis,parameterAt,quadraticRegularField,smul_eq_mul]

theorem eval_expDerivativePoly (rate s : ℝ) (z : Params I G) (a b c : G) :
    eval (quadState s z) (expDerivativePoly (I:=I) rate a b c) =
      Real.exp (s^3 * quadraticLogits z a b c) *
        (3*s^2*quadraticLogits z a b c +
          s^3*quadraticDLogits z ((2*rate)⁻¹ • quadraticRegularField (s,z)) a b c) := by
  simp only [expDerivativePoly,map_mul,map_add,map_pow,eval_X,eval_C,quadState,clockAxis,expAxis,
    eval_quadraticDStatePoly,eval_quadraticRawPoly]

theorem eval_reciprocalDerivativePoly (rate s : ℝ) (z : Params I G) (a b : G) :
    eval (quadState s z) (reciprocalDerivativePoly (I:=I) rate a b) =
      -((∑ c, Real.exp (s^3 * quadraticLogits z a b c))⁻¹)^2 *
        ∑ c, Real.exp (s^3 * quadraticLogits z a b c) *
          (3*s^2*quadraticLogits z a b c +
            s^3*quadraticDLogits z ((2*rate)⁻¹ • quadraticRegularField (s,z)) a b c) := by
  simp only [reciprocalDerivativePoly,map_mul,map_neg,map_pow,map_sum,eval_X,
    quadState,reciprocalAxis,eval_expDerivativePoly]

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.eval_quadraticCenteredPoly
#print axioms MAIS.O5Regular.eval_inverseParamPoly

#print axioms MAIS.O5Regular.eval_reciprocalDerivativePoly
