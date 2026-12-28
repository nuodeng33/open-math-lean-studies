module

public import LogRank.SquareSlotConstant

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I : Type} [Fintype I] {M R : Matrix I I ℝ} {u : ℝ}

omit [Fintype I] in
theorem factor_succ (M : Matrix I I ℝ) (n : ℕ) :
    factor M (n+1) = link (prependSlot I n) M (factor M n) := by
  ext x y
  obtain ⟨⟨i,a⟩,rfl⟩ := (prependSlot I n).surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := (prependSlot I n).surjective y
  rw [link_entry]
  exact factor_cons M i j a b

omit [Fintype I] in
theorem factor_nil (M : Matrix I I ℝ) :
    factor M 0 = Matrix.of fun _ _ => (1:ℝ) := by
  ext i j
  simp [factor]

theorem factor_short (h : Moment.Contractive M) (n : ℕ) :
    Cost (factor M n) 1 := by
  induction n with
  | zero =>
    rw [factor_nil]
    exact cost_base
  | succ n ih =>
    rw [factor_succ]
    simpa only [mul_one] using (cost_one h).link ih zero_le_one (prependSlot I n)

theorem factor_difference (h : Moment.Contractive M) (g : Moment.Contractive R)
    (hu : 0 ≤ u) (he : Cost (M-R) u) (n : ℕ) :
    Cost (factor M n - factor R n) (4^n*u) := by
  induction n with
  | zero =>
    intro v
    rw [factor_nil,factor_nil,sub_self,zero_mulVec,show en (0 : Tape I 0 → ℝ) = 0 by simp [en]]
    exact mul_nonneg (by positivity) (en_nn _)
  | succ n ih =>
    intro v
    rw [factor_succ,factor_succ]
    apply (link_error _ (cost_one g) (factor_short h n) zero_le_one zero_le_one v
      (fun _ => he _) (fun _ => ih _)).trans
    apply mul_le_mul_of_nonneg_right _ (en_nn _)
    rw [pow_succ]
    have hh : u ≤ 4^n*u := le_mul_of_one_le_left hu (one_le_pow₀ (by norm_num))
    linarith

variable {Z : Type} [Fintype Z] {d : ℕ} {H G : Op Z d}

theorem read_sensitivity (h : Moment.Contractive H) (g : Moment.Contractive G)
    (hu : 0 ≤ u) (he : Cost (H-G) u) (f : Key Z d → ℝ) (n : ℕ) :
    en (read H f n - read G f n) ≤ 4^n * u * en (read (1 : Op Z d) f n) := by
  have ht := he.transp hu
  rw [transpose_sub] at ht
  have hh (A : Op Z d) : read A f n = factor Aᵀ n *ᵥ read (1 : Op Z d) f n := by
    simpa only [Matrix.one_mul] using read_reshape 1 A f n
  rw [hh H,hh G,← sub_mulVec]
  exact factor_difference h.trans g.trans hu ht n _

theorem read_correction (H : Op Z d) (f g : Key Z d → ℝ) (c : ℝ) (n : ℕ) :
    read H (f+c • g) n = read H f n + c • read H g n := by
  funext y
  simp only [read,Pi.add_apply,Pi.smul_apply,add_dotProduct,smul_dotProduct]

end LogRank.Square
