module

public import LogRank.ForkFourier

/-! Merge repeated character labels with their square-root weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Matrix
open scoped Classical
open LogRank.Spread

variable {G L D : Type} [Fintype G]

private def coeff (p : Law G) (s : G → G) (x y : G) : ℝ :=
  if s y = x then Real.sqrt (p.val y) / Real.sqrt ((law p s).val x) else 0

private def merged (p : Law G) (s : G → G) (Q : Matrix D (G × L) ℝ) :
    Matrix D (G × L) ℝ :=
  Matrix.of fun i u => ∑ y, coeff p s u.1 y * Q i (y,u.2)

private theorem coeff_mul (p : Law G) (s : G → G) (x y : G) :
    Real.sqrt ((law p s).val x) * coeff p s x y =
      if s y = x then Real.sqrt (p.val y) else 0 := by
  by_cases h : s y = x
  · subst x
    rw [coeff,ite_eq_left rfl,ite_eq_left rfl]
    rcases (nn p y).eq_or_lt with hy|hy
    · simp [← hy]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (law_pos p s hy)).ne'
  simp [coeff,h]

private theorem root_ratio {t : ℝ} (h : 0 ≤ t) : t / Real.sqrt t = Real.sqrt t := by
  rcases h.eq_or_lt with ht|ht
  · simp [← ht]
  rw [div_eq_iff (Real.sqrt_pos.mpr ht).ne',← sq,Real.sq_sqrt h]

variable [AddCommGroup G]

private theorem merged_transpose [Fintype D] (W : Frame G) (p : Law G) (s : G → G)
    (Q : Matrix D (G × L) ℝ) (c : G → D → ℝ) (f : G → L → ℝ)
    (he : ∀ g x l, (Qᵀ *ᵥ c g) (x,l) = (Real.sqrt (p.val x) * W.char (s x) g) * f g l)
    (g x : G) (l : L) :
    ((merged p s Q)ᵀ *ᵥ c g) (x,l) =
      (Real.sqrt ((law p s).val x) * W.char x g) * f g l := by
  calc
    _ = ∑ y, coeff p s x y * (Qᵀ *ᵥ c g) (y,l) := by
      simp only [merged,mulVec,dotProduct,transpose_apply,of_apply,sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    _ = (∑ y, if s y = x then p.val y else 0) / Real.sqrt ((law p s).val x) *
            W.char x g * f g l := by
      rw [Finset.sum_div,sum_mul,sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [he,coeff]
      split
      · rename_i hy
        rw [hy]
        calc
          _ = (Real.sqrt (p.val y))^2 / Real.sqrt ((law p s).val x) *
              W.char x g * f g l := by ring
          _ = _ := by rw [Real.sq_sqrt (nn p y)]
      simp
    _ = _ := by
      change (law p s).val x / Real.sqrt ((law p s).val x) * W.char x g * f g l = _
      rw [root_ratio (nn (law p s) x)]

variable [Fintype L]

/-- The tested signal before equal character labels are grouped. -/
def signal (W : Frame G) (p : Law G) (s : G → G) (Q : Matrix D (G × L) ℝ)
    (v : L → ℝ) (g : G) : D → ℝ :=
  Q *ᵥ (fun u => (Real.sqrt (p.val u.1) * W.char (s u.1) g) * v u.2)

private theorem signal_fourier (W : Frame G) (p : Law G) (s : G → G)
    (Q : Matrix D (G × L) ℝ) (v : L → ℝ) (x : G) :
    fourier W (signal W p s Q v) x = Real.sqrt ((law p s).val x) •
      ((merged p s Q).submatrix id (fun l => (x,l)) *ᵥ v) := by
  funext i
  simp only [fourier,signal,mulVec,dotProduct,Fintype.sum_prod_type_right,
    merged,submatrix_apply,of_apply,id_eq,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = ((Fintype.card G:ℝ)⁻¹ * (∑ g, W.char (s y) g * W.char x g)) *
        (Real.sqrt (p.val y) * (Q i (y,l) * v l)) := by
      simp only [mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [W.gram,mul_assoc (coeff p s x y),← mul_assoc _ (coeff p s x y),coeff_mul]
      split
      · rw [inv_mul_cancel₀ (by positivity),one_mul]
      simp

/-- Push a test through an arbitrary relabelling of characters.
No injectivity or positivity of the individual fibre masses is needed. -/
theorem merge [Fintype D] (W : Frame G) (p : Law G) (s : G → G)
    (Q : Matrix D (G × L) ℝ) (c : G → D → ℝ) (f : G → L → ℝ) (a : ℝ)
    (he : ∀ g x l, (Qᵀ *ᵥ c g) (x,l) = (Real.sqrt (p.val x) * W.char (s x) g) * f g l)
    (hp : ∀ v : L → ℝ, (Fintype.card G:ℝ)⁻¹ * (∑ g,
      (Q *ᵥ (fun u => (Real.sqrt (p.val u.1) * W.char (s u.1) g) * v u.2)) ⬝ᵥ
      (Q *ᵥ (fun u => (Real.sqrt (p.val u.1) * W.char (s u.1) g) * v u.2))) ≤ a*(v ⬝ᵥ v)) :
    ∃ D' : Matrix D (G × L) ℝ,
      (∀ g x l, (D'ᵀ *ᵥ c g) (x,l) =
        (Real.sqrt ((law p s).val x) * W.char x g) * f g l) ∧
      (∀ v : L → ℝ, (∑ x, (law p s).val x *
        ((D'.submatrix id (fun l => (x,l)) *ᵥ v) ⬝ᵥ
         (D'.submatrix id (fun l => (x,l)) *ᵥ v))) ≤ a*(v ⬝ᵥ v)) := by
  refine ⟨merged p s Q,merged_transpose W p s Q c f he,?_⟩
  intro v
  apply le_trans _ (hp v)
  apply le_of_eq
  refine Eq.trans ?_ (parseval W (signal W p s Q v))
  apply sum_congr rfl
  intro x _
  rw [signal_fourier,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,Real.sq_sqrt (nn (law p s) x)]

end LogRank.Fork
