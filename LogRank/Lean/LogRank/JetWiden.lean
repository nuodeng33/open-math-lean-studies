module

public import LogRank.JetLetters

/-! At each point append the scaled entries of its projected probe matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X : Type} [Fintype Z] (z : X → Z → ℝ)
  (R : X → Matrix (Key Z d) (Key Z d) ℝ) (S : ℝ) (x : X)

def h := F z x * R x

def widen (i : X) : W Z d → ℝ
  | .inl a => z i a
  | .inr (p,k) => S * h z R i k p

def B := E (d := d) (widen z R S) x * J Z d

theorem h_col (p : Key Z d) :
    (h z R x).col p = F z x *ᵥ (R x).col p := rfl

theorem h_mem (p : Key Z d) : (h z R x).col p ∈ space z x :=
  F_mem _ _ _

theorem h_empty (p : Key Z d) : h z R x (empty Z d) p = 0 :=
  F_empty z x ((R x).col p)

theorem h_positive (p : Key Z d) : (h z R x).col p ∈ positive z x :=
  (mem_positive z x).mpr ⟨h_mem _ _ _ _,h_empty _ _ _ _⟩

theorem h_mass : Angle.mass (h z R x) ≤ Angle.mass (R x) :=
  (F_contractive z x).mass _

theorem widen_energy :
    widen z R S x ⬝ᵥ widen z R S x =
    z x ⬝ᵥ z x + S^2 * Angle.mass (h z R x) := by
  rw [dotProduct,Fintype.sum_sum_type,← Angle.mass_trans,Angle.mass_sum,Fintype.sum_prod_type]
  simp only [widen,← sq,mul_pow,transpose_apply,Finset.mul_sum,dotProduct]

theorem widen_bound (hr : Angle.mass (R x) ≤ 1) :
    widen z R S x ⬝ᵥ widen z R S x ≤ z x ⬝ᵥ z x + S^2 := by
  rw [widen_energy]
  exact add_le_add_right ((mul_le_mul_of_nonneg_left ((h_mass _ _ _).trans hr)
    (sq_nonneg S)).trans_eq (mul_one _)) _

theorem B_contractive : Contractive (B z R S x) := by
  intro v
  rw [B,test,← mulVec_mulVec]
  exact (E_contractive _ _ _).trans ((J_contractive _ _) _)

theorem B_trans (w : Key (W Z d) d → ℝ) :
    (B z R S x)ᵀ *ᵥ w = (J Z d)ᵀ *ᵥ E (widen z R S) x *ᵥ w := by
  rw [B,transpose_mul,E_symm,← mulVec_mulVec]

theorem J_widen_eval (i : X) :
    (J Z d)ᵀ *ᵥ eval (widen z R S i - widen z R S x) = eval (z i - z x) := by
  rw [J_eval]
  rfl

theorem B_eval (i : X) :
    (B z R S x)ᵀ *ᵥ eval (widen z R S i - widen z R S x) = eval (z i - z x) := by
  rw [B_trans,E_eval,J_widen_eval]

end LogRank.Jet
