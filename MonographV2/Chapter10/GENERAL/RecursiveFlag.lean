import GateUnion
namespace MF01.General
open Polynomial
noncomputable section

/-- Formula (3), in the centered polynomial coordinate X. The first three
basis elements are precisely X, X², X⁴. The inputs U and D are coefficients
in the earlier canonical basis with indices strictly below the previous top. -/
def canonicalFlag (u d : ℕ→ℕ→ℝ) : (j:ℕ) → P
  | 0 => X
  | 1 => X^2
  | 2 => X^4
  | j+3 =>
    let V := canonicalFlag u d (j+2)
    let U := ∑ i : Fin (j+2), C (u (j+3) i)*canonicalFlag u d i
    let D := ∑ i : Fin (j+2), C (d (j+3) i)*canonicalFlag u d i
    let W := (V+U)^2-D^2
    W - C (W.coeff 0) - ∑ i : Fin (j+3), C (W.coeff (2^i.val))*canonicalFlag u d i
termination_by j => j
decreasing_by all_goals omega

variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

theorem canonicalFlag_smooth (u d : P₀→ℕ→ℕ→ℝ)
    (hu:∀ j i,ContDiff ℝ 1 (fun p => u p j i))
    (hd:∀ j i,ContDiff ℝ 1 (fun p => d p j i)) (j:ℕ) :
    CoeffSmooth (fun p=>canonicalFlag (u p) (d p) j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|_|j
    · simpa only [canonicalFlag] using coeffSmooth_const (P₀:=P₀) X
    · simpa only [Nat.zero_add,canonicalFlag] using coeffSmooth_const (P₀:=P₀) (X^2)
    · simpa only [Nat.zero_add,Nat.reduceAdd,canonicalFlag] using coeffSmooth_const (P₀:=P₀) (X^4)
    · let V := fun p => canonicalFlag (u p) (d p) (j+2)
      let U := fun p => ∑ i : Fin (j+2), C (u p (j+3) i)*canonicalFlag (u p) (d p) i
      let D := fun p => ∑ i : Fin (j+2), C (d p (j+3) i)*canonicalFlag (u p) (d p) i
      let W := fun p => (V p+U p)^2-D p^2
      have hV : CoeffSmooth V := ih (j+2) (by omega)
      have hU : CoeffSmooth U := coeffSmooth_sum _ (fun i _ => coeffSmooth_mul (coeffSmooth_C (hu _ _)) (ih i (by have := i.isLt; omega)))
      have hD : CoeffSmooth D := coeffSmooth_sum _ (fun i _ => coeffSmooth_mul (coeffSmooth_C (hd _ _)) (ih i (by have := i.isLt; omega)))
      have hW : CoeffSmooth W := coeffSmooth_sub (coeffSmooth_pow (coeffSmooth_add hV hU) 2) (coeffSmooth_pow hD 2)
      simp only [canonicalFlag]
      change CoeffSmooth (fun p => W p - C ((W p).coeff 0) - ∑ i:Fin (j+3),C ((W p).coeff (2^i.val))*canonicalFlag (u p) (d p) i)
      exact coeffSmooth_sub (coeffSmooth_sub hW (coeffSmooth_C (hW 0)))
        (coeffSmooth_sum _ (fun i _ => coeffSmooth_mul (coeffSmooth_C (hW _)) (ih i (by have := i.isLt; omega))))

#print axioms canonicalFlag_smooth
end
end MF01.General
