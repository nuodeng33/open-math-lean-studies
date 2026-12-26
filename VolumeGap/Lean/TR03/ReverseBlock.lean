module

public import TR03.ReverseSpread
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the chosen precision block to one admissible smaller orientation.
Padding the rectangular factor by zero columns reduces the comparison
to an orthogonal change of coordinates between two square Gram products. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Reverse
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {μ : ι → ℝ} {γ δ : ℝ}

theorem pad_factor (U : Matrix ι S ℝ) (hl : Positive μ)
    (hu : (Uᵀ * U - γ • (1 : Sq S)).PosSemidef) :
    ∃ A : Sq ι, A*Aᵀ = U * diagonal (fun j : S => μ j.val) * Uᵀ ∧
      (Aᵀ*A - γ • diagonal (fun j => if j ∈ S then μ j else 0)).PosSemidef := by
  let D : Sq S := diagonal fun j => Real.sqrt (μ j.val)
  have ht : Dᵀ = D := diagonal_transpose _
  have hd : D*D = diagonal (fun j : S => μ j.val) := by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    exact funext fun i => Real.mul_self_sqrt (hl _).le
  let A := U * D * (inc S)ᵀ
  refine ⟨A,?_,?_⟩
  · unfold A
    rw [transpose_mul,transpose_mul,transpose_transpose,ht,Matrix.mul_assoc,
      Matrix.mul_assoc,← Matrix.mul_assoc (inc S)ᵀ (inc S),inc_isometry,Matrix.one_mul,
      ← Matrix.mul_assoc D D,hd]
    simp only [Matrix.mul_assoc]
  have hx := compress_psd (compress_psd hu D) (inc S)
  rw [ht,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
    hd,Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,pad_diagonal] at hx
  unfold A
  rw [transpose_mul,transpose_mul,transpose_transpose,ht]
  simp only [Matrix.mul_assoc] at hx ⊢
  exact hx

omit [Fintype ι] in
theorem floor_pad (hd : 0 ≤ δ) (ht : ∀ i ∉ S, γ * μ i ≤ δ) :
    (γ • diagonal (fun j => if j ∈ S then μ j else 0) + δ • (1 : Sq ι)
      - γ • diagonal μ).PosSemidef := by
  have he : γ • diagonal (fun j => if j ∈ S then μ j else 0) + δ • (1 : Sq ι)
      - γ • diagonal μ =
      diagonal (fun j => if j ∈ S then δ else δ-γ*μ j) := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i ∈ S <;> simp [hi]
    simp [h]
  rw [he]
  exact PosSemidef.diagonal fun i => by split; exact hd; exact sub_nonneg.mpr (ht i ‹_›)

theorem block_dominates (U : Matrix ι S ℝ) (hl : Positive μ)
    (hu : (Uᵀ * U - γ • (1 : Sq S)).PosSemidef)
    (hd : 0 ≤ δ) (ht : ∀ i ∉ S, γ * μ i ≤ δ) :
    ∃ V : Ortho ι,
      (U * diagonal (fun j : S => μ j.val) * Uᵀ + δ • (1 : Sq ι)
        - γ • gram μ V).PosSemidef := by
  obtain ⟨A,he,hp⟩ := pad_factor U hl hu
  obtain ⟨V,hV⟩ := reverse_gram_swap A
  have hm : (Aᵀ*A + δ • (1 : Sq ι) - γ • diagonal μ).PosSemidef := by
    convert hp.add (floor_pad hd ht) using 1
    abel
  have hx := compress_psd hm V.valᵀ
  rw [transpose_transpose,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,orth,Matrix.smul_mul] at hx
  refine ⟨V,?_⟩
  rw [← he,hV,gram]
  exact hx

variable {n r : ℕ}

/-- At every orientation a selected 2r-block dominates the desired multiple
of a balanced precision. -/
theorem choose_block {S : Finset (Fin (2*r))} {μ : Fin (2*r) → ℝ} (hμ : Positive μ)
    (e : S ↪ Fin n) (V : Ortho (Fin n)) (hr : 0 < r) (hn : 2*r < n)
    (hh : 2*S.card ≤ 3*r) (hd : 0 ≤ δ)
    (ht : ∀ i ∉ S, ((r:ℝ)/(28*n)) * μ i ≤ δ) :
    ∃ (f : Fin (2*r) ↪ Fin n) (W : Ortho (Fin (2*r))),
      ((gram (inflate e (fun i => μ i.val) δ) V).submatrix f f -
        ((r:ℝ)/(28*n)) • gram μ W).PosSemidef := by
  obtain ⟨f,hf⟩ := select_rows (frame_columns e V) hr (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_coe])
  rw [Fintype.card_fin] at hf
  refine ⟨f,?_⟩
  rw [inflated_block]
  exact block_dominates _ hμ hf hd ht

end TR03.Reverse
