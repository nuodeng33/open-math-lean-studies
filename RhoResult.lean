module

public import RhoChecks0
public import RhoChecks1
public import RhoChecks2
public import RhoChecks3
public import RhoEndpoints
public import RhoSign

@[expose] public section

/-! The actual coalescent Euler matrix has the required characteristic
polynomial and negative mark, with the exact rational vector certificate. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28.Rho.Data
noncomputable section

attribute [local irreducible] v w
set_option maxHeartbeats 650000

theorem v_checked (k : Fin 11) :
    rightStep (matA g) (v k.castSucc) = v k.succ := by
  funext i l
  rw [← rightFast_eq]
  fin_cases k
  · exact checkv0 i l
  · exact checkv1 i l
  · exact checkv2 i l
  · exact checkv3 i l
  · exact checkv4 i l
  · exact checkv5 i l
  · exact checkv6 i l
  · exact checkv7 i l
  · exact checkv8 i l
  · exact checkv9 i l
  · exact checkv10 i l

theorem w_checked (k : Fin 10) :
    leftStep (matA g) (w k.castSucc) = w k.succ := by
  funext i l
  rw [← leftFast_eq]
  fin_cases k
  · exact checkw0 i l
  · exact checkw1 i l
  · exact checkw2 i l
  · exact checkw3 i l
  · exact checkw4 i l
  · exact checkw5 i l
  · exact checkw6 i l
  · exact checkw7 i l
  · exact checkw8 i l
  · exact checkw9 i l

def G (ρ : ℝ) : Fin 11 → ℝ := fun i => eval ρ (g i)
def A (ρ : ℝ) : Matrix (Fin 11) (Fin 11) ℝ :=
  shiftedCollision (G ρ) - ρ • 1
def D (ρ : ℝ) : Matrix (Fin 11) (Fin 11) ℝ :=
  companionPolynomial 0 (G ρ)*(1+nodeCompanion 0)

theorem G_first (ρ : ℝ) : G ρ 0 = 1 := by
  change eval ρ (g 0) = _
  rw [g_zero,eval_one]

theorem A_eval (ρ : ℝ) : Matrix.map (matA g) (eval ρ) = A ρ := by ext i j : 1; exact matA_transport ρ g i j
theorem D_eval (ρ : ℝ) : Matrix.map (matD g) (eval ρ) = D ρ := by ext i j : 1; exact matD_transport ρ g i j

theorem v_eval_eq (ρ : ℝ) (hρ : ρ^11 = (Nat.factorial 11 : ℝ)) (k : ℕ) (hk : k < 12) (i : Fin 11) :
    eval ρ (v ⟨k,hk⟩ i) = (A ρ ^ k) i (Fin.last 10) := by
  induction k generalizing i with
  | zero =>
    change eval ρ (v 0 i) = _
    rw [v_zero,pow_zero]
    by_cases hi : i=Fin.last 10
    · subst i; rw [Pi.single_eq_same,Matrix.one_apply_eq,eval_one]
    · rw [Pi.single_eq_of_ne hi,Matrix.one_apply_ne hi,eval_zero]
  | succ k ih =>
    let l : Fin 11 := ⟨k,by omega⟩
    have H := congrArg (fun r : Fin 11 → C => eval ρ (r i)) (v_checked l)
    change eval ρ (rightStep (matA g) (v l.castSucc) i) = eval ρ (v ⟨k+1,hk⟩ i) at H
    rw [rightStep_transport ρ hρ (matA g) (v l.castSucc) i,A_eval ρ] at H
    rw [← H,pow_succ',Matrix.mul_apply]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    have HH := ih (by omega) j
    change eval ρ (v l.castSucc j) = _ at HH
    rw [HH]

theorem w_eval_eq (ρ : ℝ) (hρ : ρ^11 = (Nat.factorial 11 : ℝ)) (k : ℕ) (hk : k < 11) (i : Fin 11) :
    eval ρ (w ⟨k,hk⟩ i) = (A ρ ^ k) 0 i := by
  induction k generalizing i with
  | zero =>
    change eval ρ (w 0 i) = _
    rw [w_zero,pow_zero]
    by_cases hi : i=0
    · subst i; rw [Pi.single_eq_same,Matrix.one_apply_eq,eval_one]
    · rw [Pi.single_eq_of_ne hi,Matrix.one_apply_ne (Ne.symm hi),eval_zero]
  | succ k ih =>
    let l : Fin 10 := ⟨k,by omega⟩
    have H := congrArg (fun r : Fin 11 → C => eval ρ (r i)) (w_checked l)
    change eval ρ (leftStep (matA g) (w l.castSucc) i) = eval ρ (w ⟨k+1,hk⟩ i) at H
    rw [leftStep_transport ρ hρ (matA g) (w l.castSucc) i,A_eval ρ] at H
    rw [← H,pow_succ,Matrix.mul_apply]
    simp only [Matrix.vecMul,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    have HH := ih (by omega) j
    change eval ρ (w l.castSucc j) = _ at HH
    rw [HH]

theorem A_terminal (ρ : ℝ) (hρ : ρ^11 = (Nat.factorial 11 : ℝ)) (i : Fin 11) :
    (A ρ ^ 11) i (Fin.last 10) = 0 := by
  rw [← v_eval_eq ρ hρ 11 (by decide) i]
  change eval ρ (v 11 i) = 0
  rw [v_terminal,Pi.zero_apply,eval_zero]

theorem exact_coalescent_spectrum (ρ : ℝ) (hρ : ρ^11 = (Nat.factorial 11 : ℝ)) :
    (shiftedCollision (G ρ)).charpoly = ((Polynomial.X : ℝ[X])-Polynomial.C ρ)^11 :=
  shiftedCollision_terminal_spectrum (G ρ) (G_first ρ) ρ (A_terminal ρ hρ)

theorem exact_coalescent_mark_value (ρ : ℝ) (hρ : ρ^11 = (Nat.factorial 11 : ℝ)) :
    shiftedMark 0 (G ρ) ρ 10 = eval ρ T := by
  let E := shiftedCollision (G ρ)
  have hB : upperBand 1 (A ρ) := by
    intro i j hij
    have hi : i ≠ j := by intro he; subst j; omega
    simp [A,Matrix.one_apply_ne hi,shiftedCollision_band (G ρ) i j hij]
  have hS (i j : Fin 11) (he : i.val+1 = j.val) : A ρ i j = j.val := by
    have hi : i ≠ j := by intro hi; subst j; omega
    simp [A,Matrix.one_apply_ne hi,shiftedCollision_superdiag (G ρ) (G_first ρ) i j he]
  have H := hess_trace_rank_one_contraction (A ρ) (D ρ) hB hS (A_terminal ρ hρ)
  change Matrix.trace ((A ρ)^10*D ρ) = _
  rw [H]
  have hR (i : Fin 11) :
      eval ρ (dv i) = ∑ j, D ρ i j * (A ρ ^ 10) j (Fin.last 10) := by
    rw [← checked_dv,rightStep_transport ρ hρ (matD g) (v 10) i,D_eval ρ]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a => D ρ i j*a) (v_eval_eq ρ hρ 10 (by decide) j)
  have hP := congrArg (eval ρ) checked_pair
  rw [pair_transport ρ hρ,eval_smul,Rat.cast_natCast] at hP
  have hE : (∑ j, (A ρ ^ 10) 0 j * ∑ i, D ρ j i * (A ρ ^ 10) i (Fin.last 10)) =
      (∑ j, eval ρ (w 10 j) * eval ρ (dv j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hR]
    have HH := w_eval_eq ρ hρ 10 (by decide) j
    change eval ρ (w 10 j) = _ at HH
    rw [HH]
  rw [hE,hP,mul_comm, mul_div_cancel_right₀ _ (by positivity : (Nat.factorial 10 : ℝ) ≠ 0)]

theorem exact_coalescent_negative_mark (ρ : ℝ) (hρ : 0 < ρ)
    (h : ρ^11 = (Nat.factorial 11 : ℝ)) :
    shiftedMark 0 (G ρ) ρ 10/ρ^11 < 0 := by
  rw [exact_coalescent_mark_value ρ h,h]
  exact (checked_mark_interval ρ hρ h).2.trans (by norm_num)

#print axioms IE28.Rho.Data.exact_coalescent_spectrum
#print axioms IE28.Rho.Data.exact_coalescent_negative_mark

end
end IE28.Rho.Data
