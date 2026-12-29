module

public import LogRank.SlotDualCore

/-! Bounds on one directional probe and on the sum of Euclidean lengths
for the vectors read from two polar contractions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotDual

open Finset Matrix Angle Real
variable {X I D : Type} [Fintype X] [Fintype I] [Fintype D]
  {A : Matrix X I ℝ} {L : Matrix (D × I) X ℝ} {H : Matrix I X ℝ}

private def probe (R : Matrix I I ℝ) (v : D → ℝ) : Matrix I (D × I) ℝ :=
  Matrix.of fun k p => v p.1 * R p.2 k

private theorem probe_mass (R : Matrix I I ℝ) (v : D → ℝ) :
    mass (probe R v) = (v ⬝ᵥ v) * mass R := by
  rw [← mass_trans, mass_sum, Fintype.sum_prod_type, dotProduct, Finset.sum_mul]
  apply sum_congr rfl
  intro d _
  simp only [mass_sum, transpose_apply, probe, Matrix.of_apply, mul_pow, sq (v d), Finset.mul_sum]

private def response (A : Matrix X I ℝ) (L : Matrix (D × I) X ℝ) (H : Matrix I X ℝ)
    (v : D → ℝ) : Matrix X I ℝ :=
  (probe (H * A) v * L)ᵀ

private theorem response_mass (ha : mass A = 1) (hl : PolarTest Lᵀ) (hh : PolarTest Hᵀ)
    (v : D → ℝ) : mass (response A L H v) ≤ v ⬝ᵥ v := by
  have hm : mass (H * A) ≤ 1 := by
    rw [← mass_trans, transpose_mul]
    exact (hh Aᵀ).trans_eq ((mass_trans A).trans ha)
  have hl' : PolarTest L := by
    intro J _ M
    simpa only [transpose_transpose] using SwapDual.flip hl M
  rw [response, mass_trans]
  apply (hl' _).trans
  rw [probe_mass]
  exact (mul_le_mul_of_nonneg_left hm (nn v)).trans_eq (mul_one _)

private theorem response_dot (A : Matrix X I ℝ) (L : Matrix (D × I) X ℝ) (H : Matrix I X ℝ)
    (x : X) (v : D → ℝ) :
    SlotDual.read A L H x ⬝ᵥ v = A x ⬝ᵥ response A L H v x := by
  simp only [dotProduct, SlotDual.read, response, transpose_apply, Matrix.mul_apply, probe,
    Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro d _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro y _
  ring

private theorem mass_rows (A : Matrix X I ℝ) : (∑ x, A x ⬝ᵥ A x) = mass A := by
  simp only [mass_sum, dotProduct, sq]

private theorem collect {b g : X → ℝ} {s : ℝ} (ha : mass A = 1)
    (hb : ∀ x, 0 ≤ b x) (hs : (∑ x, b x) ≤ s)
    (hg : ∀ x, (g x)^2 ≤ (A x ⬝ᵥ A x) * b x) :
    (∑ x, g x) ≤ √s := by
  have hx (x : X) := nn (A x)
  have hp (x : X) : g x ≤ √(A x ⬝ᵥ A x) * √(b x) := by
    rw [← sqrt_mul (hx x)]
    exact le_sqrt_of_sq_le (hg x)
  refine (sum_le_sum fun x _ => hp x).trans ((sum_sqrt_mul_sqrt_le univ hx hb).trans ?_)
  rw [mass_rows, ha, Real.sqrt_one, one_mul]
  exact Real.sqrt_le_sqrt hs

theorem read_bound (ha : mass A = 1) (hl : PolarTest Lᵀ) (hh : PolarTest Hᵀ)
    (v : D → ℝ) :
    (∑ x, |SlotDual.read A L H x ⬝ᵥ v|) ≤ √(v ⬝ᵥ v) := by
  let R := response A L H v
  refine collect ha (fun x => nn (R x)) ((mass_rows R).trans_le (response_mass ha hl hh v)) ?_
  intro x
  rw [sq_abs, response_dot]
  exact cs _ _

theorem read_total (ha : mass A = 1) (hl : PolarTest Lᵀ) (hh : PolarTest Hᵀ) :
    (∑ x, √(SlotDual.read A L H x ⬝ᵥ SlotDual.read A L H x)) ≤ √(Fintype.card D : ℝ) := by
  classical
  let R (d : D) := response A L H (Pi.single d 1)
  have hm (d : D) : mass (R d) ≤ 1 := by
    simpa only [single_dotProduct, Pi.single_eq_same, one_mul] using
      response_mass ha hl hh (Pi.single d 1)
  let b (x : X) := ∑ d, R d x ⬝ᵥ R d x
  have hb (x : X) : 0 ≤ b x := sum_nonneg fun d _ => nn (R d x)
  have hs : (∑ x, b x) ≤ (Fintype.card D : ℝ) := by
    unfold b
    rw [sum_comm]
    simp only [mass_rows]
    exact (sum_le_sum fun d _ => hm d).trans_eq (by simp)
  refine collect ha hb hs ?_
  intro x
  rw [Real.sq_sqrt (nn _), dotProduct, show b x = ∑ d, R d x ⬝ᵥ R d x from rfl, Finset.mul_sum]
  apply sum_le_sum
  intro d _
  have h := response_dot A L H x (Pi.single d 1)
  rw [dotProduct_single, mul_one] at h
  rw [h, ← sq]
  exact cs _ _

end LogRank.SlotDual
