module

public import LogRank.WeaveAligned

/-! Changing orientation and both degree budgets preserves the shared factor representation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable {F G : U → U → ℝ} {α β : ℝ}

theorem Aligned.swap (h : Aligned F m n α) : Aligned (Function.swap F) m n α := by
  obtain ⟨I,_,u,v,hu,hv,hd⟩ := h
  let a := √((n+1:ℝ)/(m+1:ℝ))
  have ha : 0 < a := by unfold a; positivity
  have he : (m+1:ℝ)*a^2 = n+1 := by
    rw [show a = √((n+1:ℝ)/(m+1:ℝ)) from rfl,Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨I,inferInstance,fun p => a • v p,fun q => a⁻¹ • u q,?_,?_,?_⟩
  · intro p
    rw [sq_smul,← mul_assoc,he]
    exact hv p
  · intro q
    rw [sq_smul,← mul_assoc,inv_pow,← he,mul_inv_cancel_right₀ (pow_ne_zero _ ha.ne')]
    exact hu q
  intro p q
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_inv_cancel_left₀ ha.ne',
    dotProduct_comm,hd]

theorem Aligned.turn (h : Aligned F m n α) (k : ℕ) : Aligned (Weave.turn k F) m n α := by
  unfold Weave.turn
  split
  · exact h
  exact h.swap

theorem Aligned.scale (h : Aligned F k d α) (ht : 0 ≤ t)
    (hu : t*(m+1:ℝ) ≤ ρ*(k+1:ℝ))
    (hv : t*(n+1:ℝ) ≤ ρ*(d+1:ℝ)) (hr : 0 ≤ ρ) :
    Aligned (t • F) m n (ρ*α) := by
  obtain ⟨I,_,u,v,h₁,h₂,hd⟩ := h
  have step (a b : ℝ) (v : I → ℝ) (he : t*a ≤ ρ*b) (hs : b*(v ⬝ᵥ v) ≤ α) :
      a*((√t • v) ⬝ᵥ (√t • v)) ≤ ρ*α := by
    rw [sq_smul,sq_sqrt ht,← mul_assoc,mul_comm a]
    exact (mul_le_mul_of_nonneg_right he (Angle.nn v)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs hr)
  refine ⟨I,inferInstance,fun p => √t • u p,fun q => √t • v q,
    fun p => step _ _ _ hu (h₁ p),fun q => step _ _ _ hv (h₂ q),?_⟩
  intro p q
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    sq_sqrt ht,hd]
  rfl

end LogRank.Weave
