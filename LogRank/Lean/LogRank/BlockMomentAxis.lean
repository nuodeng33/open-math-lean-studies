module

public import LogRank.BlockMomentProjection
public import LogRank.BlockMomentChart

/-! Choose the order of the two factors so that only the lower spectral directions are used recursively. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockMoment

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm PairLaw
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype Y]
  {f : X → Y → Bool} {a : X → I → ℝ} {B : Y → I → ℝ} {x : X}

variable {H R : Matrix I I ℝ}

def side (f : X → Y → Bool) (B : Y → I → ℝ)
    (x : X) (H R : Matrix I I ℝ) (j : I) :=
  (-1/2:ℝ) • ((1-H) * slice f B x ((1+H) j) * (1-R))

theorem act (h : Project H) (v w : I → ℝ) (j : I) :
    (side f B x H R j *ᵥ v) ⬝ᵥ w = (-1/2:ℝ) *
      (((1+H) *ᵥ (slice f B x ((1-R) *ᵥ v) *ᵥ ((1-H) *ᵥ w))) j) := by
  rw [side,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,smul_dotProduct,smul_eq_mul]
  congr 1
  rw [dotProduct_comm,form,transpose_sub,h.1,transpose_one,
    interchange f B x ((1+H) j),form,symm,dotProduct_comm]
  rfl

theorem dual (h : Project H) (hp : Project R) (v : I → ℝ) (j : I) :
    (side f B x H R j)ᵀ *ᵥ v = (-1/2:ℝ) •
      ((1-R) *ᵥ (slice f B x ((1-H) *ᵥ v) *ᵥ ((1+H) j))) := by
  rw [side,transpose_smul,transpose_mul,transpose_mul,transpose_sub,transpose_sub,
    transpose_one,h.1,hp.1,symm,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,interchange]

def Low (f : X → Y → Bool) (B : Y → I → ℝ) (x : X) (H : Matrix I I ℝ) (k : ℕ) :=
  ∀ u, mass (slice f B x ((1-H) *ᵥ u)) ≤ k*(u ⬝ᵥ u)

theorem Low.cost (hl : Low f B x H k) (h : Project H) (hp : Project R)
    (he : fee R ≤ k) : Price R (side f B x H R) k := by
  refine ⟨he,fun v => ?_⟩
  let M := slice f B x ((1-H) *ᵥ v)
  simp_rw [dual h hp,sq_smul]
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun j _ => hp.erase (M *ᵥ ((1+H) j))) (sq_nonneg _))
  have hv : mass M ≤ k*(v ⬝ᵥ v) := hl v
  linarith only [h.sum M,hv]

end LogRank.BlockMoment
