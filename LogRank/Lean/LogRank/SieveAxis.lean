module

public import LogRank.SieveRank

/-! A single output coordinate detects a full-size singular value on a scaled identity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



variable {n : ℕ} {s : ℝ}
def axis (j : Fin n) : Matrix Unit (Fin n) ℝ :=
  Matrix.of fun _ i => if i = j then 1 else 0
def pick (j : Fin n) (s : ℝ) : Matrix Unit (Fin n × Unit) ℝ :=
  Matrix.of fun _ p => if p.1 = j then s else 0
def diag (n : ℕ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ := s • 1

theorem one_site (v : Fin n → ℝ) (j : Fin n) :
    (v j)^2 ≤ v ⬝ᵥ v := by
  simpa only [sq,dotProduct] using single_le_sum (f := fun i => (v i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

theorem axis_short (j : Fin n) : Contractive (axis j) := by
  intro v
  simpa [test,mulVec,dotProduct,axis,sq] using one_site v j

theorem pick_short (j : Fin n) (hs : s^2 ≤ 1) : Contractive (pick j s) := by
  intro v
  have h := one_site (fun i => v (i,())) j
  have hh := (mul_le_of_le_one_left (sq_nonneg (v (j,()))) hs).trans h
  simpa [test,mulVec,dotProduct,pick,Fintype.sum_prod_type,ite_mul,← sq,mul_pow] using hh

theorem diag_image (j : Fin n) (s : ℝ) :
    flat (diag n s * (axis j)ᵀ) = (pick j s)ᵀ *ᵥ (fun _ => 1) := by
  ext ⟨i,u⟩
  simp [diag,flat,axis,pick,mulVec,dotProduct,mul_ite]

theorem pick_price (j : Fin n) (R : Matrix (Fin n) J ℝ)
    (w : Unit → ℝ) (hw : w ⬝ᵥ w = 1) :
    probe (pick j s) R w = s^2 * ∑ k, (R j k)^2 := by
  have hh : (w ())^2 = 1 := by simpa [dotProduct,sq] using hw
  rw [probe,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  simp [test,dotProduct,mulVec,pick,tens,Fintype.sum_prod_type,ite_mul,← sq,mul_pow,hh]

theorem diag_reject {τ : ℝ} (j : Fin n) (ht : 0 < τ) (hs : τ < s) :
    ¬opLE (diag n s * (axis j)ᵀ) τ := by
  intro h
  have he := h (fun _ => 1)
  have hh : s^2 ≤ τ^2 := by
    simpa [diag,axis,test,mulVec,dotProduct,ite_mul,sq] using he
  exact (pow_lt_pow_left₀ hs ht.le (by decide : 2 ≠ 0)).not_ge hh

end LogRank.Sieve
