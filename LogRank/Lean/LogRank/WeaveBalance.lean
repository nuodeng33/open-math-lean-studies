module

public import LogRank.WeavePowers

/-! Normalizing the two orientations gives the geometric mean of the two savings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype I] {a : X → I → ℝ} {b₀ : Y → I → ℝ}

variable {Γ e : ℝ} {F : X → Y → ℝ}

def base (m n : ℕ) (Γ : ℝ) := Γ / √((m+1:ℝ)*(n+1:ℝ))

theorem root_pair (h : 0 < Γ) (m n : ℕ) :
    √(base m n Γ*(m+1:ℝ))*√(base m n Γ*(n+1:ℝ)) = Γ := by
  have hd : 0 < base m n Γ := by unfold base; positivity
  rw [← Real.sqrt_mul (by positivity),mul_mul_mul_comm,← sq,base,div_pow,
    Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity),Real.sqrt_sq h.le]

theorem Aligned.lift (h : Aligned (layer a b₀ m n) m n e)
    (hg : 0 < Γ) (hf : ∀ i y, a i ⬝ᵥ b₀ y = F i y / Γ) :
    PairBlock.Lift F (power a m) (power b₀ n) (base m n Γ * e) := by
  obtain ⟨K,_,u,v,hu,hv,hs⟩ := h
  have hd : 0 < base m n Γ := by unfold base; positivity
  refine ⟨K,inferInstance,
    fun i => Matrix.of fun j => √(base m n Γ*(m+1:ℝ)) • u (i,j),
    fun y => Matrix.of fun x => √(base m n Γ*(n+1:ℝ)) • v (x,y),?_,?_,?_⟩
  · intro i j
    change (√(base m n Γ*(m+1:ℝ)) • u (i,j)) ⬝ᵥ (√(base m n Γ*(m+1:ℝ)) • u (i,j)) ≤ _
    rw [sq_smul,sq_sqrt (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu (i,j)) hd.le
  · intro y x
    change (√(base m n Γ*(n+1:ℝ)) • v (x,y)) ⬝ᵥ (√(base m n Γ*(n+1:ℝ)) • v (x,y)) ≤ _
    rw [sq_smul,sq_sqrt (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv (x,y)) hd.le
  intro i y j x
  change (√(base m n Γ*(m+1:ℝ)) • u (i,j)) ⬝ᵥ (√(base m n Γ*(n+1:ℝ)) • v (x,y)) = _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,root_pair hg,hs,power_dot,power_dot,dotProduct_comm (a x)]
  simp only [layer,hf]
  field_simp

theorem UnitPair.low (hc : UnitPair a b₀ Γ⁻¹) (hg : 0 < Γ)
    (hf : ∀ i y, a i ⬝ᵥ b₀ y = F i y / Γ)
    (h : size m n Γ⁻¹ ≤ 1/4) :
    PairBlock.Lift F (power a m) (power b₀ n)
      (base m n Γ * (1+4*size m n Γ⁻¹)) :=
  (hc.aligned (by unfold size; positivity) h le_rfl).lift hg hf

end LogRank.Weave
