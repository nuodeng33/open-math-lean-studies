module

public import LogRank.GaussianPositive

/-! Keeping the first two terms of the exponential yields a
finite certificate for every affine target. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}

def term (A : Matrix I I ℝ) (n : ℕ) :=
  ((n.factorial:ℝ)⁻¹) • A.map (fun z => z^n)

omit [Fintype I] in
theorem term_psd (h : A.PosSemidef) (n : ℕ) : (term A n).PosSemidef :=
  (powers h n).smul (by positivity)

theorem exp_form (A : Matrix I I ℝ) (u : I → ℝ) :
    HasSum (fun n => u ⬝ᵥ term A n *ᵥ u) (u ⬝ᵥ A.map Real.exp *ᵥ u) := by
  simp only [dotProduct,mulVec,Matrix.map_apply]
  refine hasSum_sum (fun i _ => HasSum.mul_left _ (hasSum_sum fun j _ =>
    HasSum.mul_right _ ?_))
  simpa only [term,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,div_eq_inv_mul,
    Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (A i j)

theorem term_initial (h : A.PosSemidef) (u : I → ℝ) :
    (∑ i, u i)^2 + u ⬝ᵥ A *ᵥ u ≤ u ⬝ᵥ A.map Real.exp *ᵥ u := by
  have ht := exp_form A u
  have hh (n : ℕ) : 0 ≤ u ⬝ᵥ term A n *ᵥ u := by
    simpa using (term_psd h n).dotProduct_mulVec_nonneg u
  have hm := (ht.summable.sum_le_tsum {0,1} (fun i _ => hh i)).trans_eq ht.tsum_eq
  have ha : term A 1 = A := by ext i j; simp [term]
  have hb : u ⬝ᵥ term A 0 *ᵥ u = (∑ i, u i)^2 := by
    simp [term,mulVec,dotProduct,sq,Finset.sum_mul]
  simpa only [sum_pair (by decide : (0:ℕ)≠1),ha,hb] using hm

def stepData (z : X → Z → ℝ) (x : X) : Matrix X Z ℝ :=
  Matrix.of fun i => z i - z x

def centered (t : ℝ) (z : X → Z → ℝ) (x : X) :=
  t • (stepData z x * (stepData z x)ᵀ)

def localize (z : X → Z → ℝ) (x : X) (t : ℝ) (u : X → ℝ) : X → ℝ :=
  fun i => kernel t z i x * u i

omit [Fintype X] in
theorem centered_pos (ht : 0 ≤ t) (z : X → Z → ℝ) (x : X) :
    (centered t z x).PosSemidef := by
  have h := (transpose_pos (stepData z x)ᵀ).smul ht
  simpa only [centered,transpose_transpose] using h

omit [Fintype X] in
theorem reanchor (t : ℝ) (z : X → Z → ℝ) (x i j : X) :
    kernel t z i j = kernel t z i x * kernel t z j x * exp (centered t z x i j) := by
  have he := g_split t (z i - z x) (z j - z x)
  rw [gauss,sub_sub_sub_cancel_right] at he
  exact he

theorem initial (ht : 0 ≤ t) (z : X → Z → ℝ) (x : X) (u : X → ℝ) :
    let w := localize z x t u
    let v := (stepData z x)ᵀ *ᵥ w
    (∑ i, w i)^2 + t * (v ⬝ᵥ v) ≤ u ⬝ᵥ kernel t z *ᵥ u := by
  let w := localize z x t u
  have he : w ⬝ᵥ (centered t z x).map Real.exp *ᵥ w = u ⬝ᵥ kernel t z *ᵥ u := by
    simp only [dotProduct,mulVec,Finset.mul_sum,Matrix.map_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [reanchor t z x i j]
    unfold w localize
    ring
  have hh := (term_initial (centered_pos ht z x) w).trans_eq he
  rw [centered,smul_mulVec,dotProduct_smul,smul_eq_mul,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose] at hh
  exact hh

def target (z : X → Z → ℝ) (x : X) (t : ℝ) (g : X → ℝ) : X → ℝ :=
  fun i => kernel t z i x * g i

theorem pair_target (z : X → Z → ℝ) (x : X) (t : ℝ) (u : X → ℝ) (w : Z → ℝ) :
    u ⬝ᵥ target z x t (fun i => z i ⬝ᵥ w) =
      (∑ i, localize z x t u i) * (z x ⬝ᵥ w) + ((stepData z x)ᵀ *ᵥ localize z x t u) ⬝ᵥ w := by
  rw [mulVec_transpose,← dotProduct_mulVec]
  conv =>
    rhs
    rw [Finset.sum_mul]
    arg 2
    rw [dotProduct]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show (stepData z x *ᵥ w) i = z i ⬝ᵥ w - z x ⬝ᵥ w from sub_dotProduct _ _ _]
  unfold target localize
  ring

end LogRank.Angle
