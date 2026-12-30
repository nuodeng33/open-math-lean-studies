import KSFullGramClosed

namespace KSGram
open KSFull KSClifford KSClifford.System KSTorus
open scoped Matrix
noncomputable section

def truncate (x : VR) : Fin 8 → ℝ := ![x 3,x 1,x 2,x 4,x 5,x 6,x 7,x 8]

theorem truncateOne {x : VR} (h : x 0 = 0) : includeV ℝ 1 (truncate x) = x := by
  funext i
  fin_cases i <;> norm_num [includeV,truncate]
  exact h.symm

theorem firstZero (x : Fin 8 → ℝ) : includeV ℝ 1 x 0 = 0 := by simp [includeV]

theorem invariantIff {J X : M ℝ} (j : J*J = -1) :
    D₂ J X = 0 ↔ J*X*Jᵀ = X := by
  constructor
  · intro k
    have h := eq_neg_of_add_eq_zero_right k
    rw [Matrix.mul_assoc,h,mul_neg,←Matrix.mul_assoc,j,neg_mul,one_mul,neg_neg]
  intro k
  have h := congrArg (fun Y => J * Y) k
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,j,neg_mul,one_mul,neg_mul] at h
  rw [D₂,←h,neg_add_cancel]

def fiberAtOne (U : Submodule ℝ V6) (X : M ℝ) : Prop :=
  Xᵀ = -X ∧ ∀ x y : Fin 8 → ℝ,
    tail6 (includeV ℝ 1 x) ∈ U → tail6 (includeV ℝ 1 y) ∈ U →
    ∀ (hx : vDot ℝ 1 x x = 1) (hy : vDot ℝ 1 y y = 1) (h : vDot ℝ 1 x y = 0),
      polarized (origin x y hx hy h) ∧ periodV ℝ 1 x y * X * (periodV ℝ 1 x y)ᵀ = X

theorem sameFiber (U : Submodule ℝ V6) : fiberAtOne U = fixed U := by
  funext X
  apply propext
  constructor
  · intro k
    refine ⟨k.1,?_⟩
    intro x y px py a b d
    have f := truncateOne px
    have g := truncateOne py
    have e : ∀ r s, vDot ℝ 1 (truncate r) (truncate s) =
        (fibre ℝ).dot (includeV ℝ 1 (truncate r)) (includeV ℝ 1 (truncate s)) :=
      fun r s => (isometryV ℝ 1 _ _).symm
    have r := (k.2 (truncate x) (truncate y) (by rwa [f]) (by rwa [g])
      (by rw [e,f,d.1]) (by rw [e,g,d.2.1]) (by rw [e,f,g,d.2.2])).2
    rw [periodV,f,g] at r
    exact (invariantIff ((fibre ℝ).complex _ _ d.1 d.2.1 d.2.2)).mpr r
  intro k
  refine ⟨k.1,?_⟩
  intro x y a b hx hy h
  have d := (starting 1 x y hx hy h).1
  exact ⟨allPeriods (by norm_num : (0:ℚ)<1) _ _ hx hy h,
    (invariantIff ((fibre ℝ).complex _ _ d.1 d.2.1 d.2.2)).mp
      (k.2 _ _ (firstZero _) (firstZero _) a b d)⟩

end
end KSGram
