module

public import RankCompetition.NR01.TransferScaleTurn
public import RankCompetition.NR01.TransferScalePhase

/-! Simultaneous necessary conditions for unrestricted real
factorizations. At every primitive power the support carries
a complex rank-one decomposition of the transformed slack
matrix. Every nonzero cell requires either an aligned label
or a pair bracketing the target ray. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Polynomial Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale
open OddPower

variable {n k r : ℕ} {x y : ℝ}

lemma image_value {σ : ℂ ≃+* ℂ} (hs : σ (generator n) = generator n ^ k)
    (h : Rel n k x y) : σ (x:ℂ) = y := by
  obtain ⟨P,Q,h₁,h₂,h₃⟩ := h
  have ht (P : ℤ[X]) : σ (aeval (generator n) P) = aeval (generator n^k) P := by
    rw [← hs]
    exact (aeval_algHom_apply σ.toRingHom.toIntAlgHom _ P).symm
  have he := congrArg σ h₁
  rw [map_mul,ht,ht,h₂] at he
  exact mul_right_cancel₀ h₃ he.symm

def target (k : ℕ) (i j : Fin n) := scaled (k*theta n) (length i j)

structure Shadow (k : ℕ) (U : Fin n → Fin r → ℝ) (V : Fin r → Fin n → ℝ)
    (A : Fin n → Fin r → ℂ) (B : Fin r → Fin n → ℂ) : Prop where
  rows : ∀ i l, A i l = 0 ↔ U i l = 0
  cols : ∀ l j, B l j = 0 ↔ V l j = 0
  exactSum : ∀ i j, ∑ l, A i l*B l j = (target k i j : ℂ)

variable {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}
  {A : Fin n → Fin r → ℂ} {B : Fin r → Fin n → ℂ}

theorem shadow (hn : 3 ≤ n) (hk : Nat.Coprime k n)
    (h : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    ∃ A B, Shadow k U V A B := by
  obtain ⟨σ,hs⟩ := automorphism (by omega : 0 < n) hk
  refine ⟨fun i l => σ ((2*cos (theta n)*U i l:ℝ):ℂ),
    fun l j => σ (V l j:ℂ),?_,?_,?_⟩
  · intro i l
    have hc := (Odd.Gon.cos_pos hn).ne'
    have hh : Complex.cos ((theta n : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cos]
      exact Complex.ofReal_ne_zero.mpr hc
    simp [hh]
  · intro l j
    simp
  intro i j
  rw [target,← image_value hs (entry (by omega) k i j),h,mul_sum,Complex.ofReal_sum,map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← map_mul,← Complex.ofReal_mul,mul_assoc]

theorem Shadow.direction (h : Shadow k U V A B) (i j) (ht : target k i j ≠ 0) :
    let z := fun l => (target k i j:ℂ)*A i l*B l j
    (∃ l, Aligned (z l)) ∨ ∃ l m, Bracket (z l) (z m) := by
  let z := fun l => (target k i j:ℂ)*A i l*B l j
  have he : ∑ l, z l = ((target k i j^2:ℝ):ℂ) := by
    simp only [z,mul_assoc,← mul_sum,h.exactSum,Complex.ofReal_mul,pow_two]
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  rw [Complex.re_sum,Complex.ofReal_re] at hr
  rw [Complex.im_sum,Complex.ofReal_im] at hi
  exact bracket z (hr.symm ▸ sq_pos_of_ne_zero ht) hi

end RankCompetition.NR01.Transfer.Scale
