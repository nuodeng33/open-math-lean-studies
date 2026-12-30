import TiltRadical
import ShortWitness

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {τ : Type*} [Fintype τ] {F : Type*} {Q : Matrix ι ι ℤ}

open TiltChoice
def outer (z : ι → ℤ) := vecMulVec z z

omit [Fintype ι] [DecidableEq ι] in
theorem converted (z : ι → ℤ) :
    toR (outer z) = vecMulVec (castVec z) (castVec z) := by
  ext i j
  simp [toR,outer,vecMulVec,castVec]

omit [Fintype ι] [DecidableEq ι] in
theorem outer_ne {z : ι → ℤ} (hz : z ≠ 0) : outer z ≠ 0 := by
  intro he
  apply hz
  funext i
  have h : z i * z i = 0 := congrArg (fun M => M i i) he
  exact mul_self_eq_zero.mp h

omit [Fintype ι] [DecidableEq ι] in
theorem outer_symm (z : ι → ℤ) : (toR (outer z)).IsSymm := by
  rw [converted]
  apply Matrix.ext
  simp [vecMulVec,mul_comm]

omit [DecidableEq ι] in
theorem square (z : ι → ℤ) (x : ι → ℝ) :
    cost (toR (outer z)) x = (castVec z ⬝ᵥ x)^2 := by
  rw [cost,converted,vecMulVec_mulVec]
  rw [dotProduct_smul,dotProduct_comm x,sq]
  rfl

omit [DecidableEq ι] in
theorem outer_price (z : ι → ℤ) (A : Matrix τ ι ℝ) :
    (A * toR (outer z) * Aᵀ).trace = (A *ᵥ castVec z) ⬝ᵥ (A *ᵥ castVec z) := by
  rw [converted,mul_vecMulVec,vecMulVec_mul,vecMul_transpose,trace_vecMulVec]

omit [DecidableEq ι] in
theorem certify (hs : (toR Q).IsSymm) {x : ι → ℝ}
    (hn : Around (toR Q) x) (he : cost (toR Q) x = 0) : (toR Q).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  exact ⟨by rwa [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial],
      fun z => by rw [star_trivial]; exact full_nonneg hn he z⟩

end
end TestCost
