module

public import LogRank.SquareSlotCost

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

abbrev Tape (I : Type) (n : ℕ) := Fin n → I

variable {I H A E : Type} {n : ℕ}

def prependSlot (I : Type) (n : ℕ) : I × Tape I n ≃ Tape I (n+1) where
  toFun x := Match.cons x.1 x.2
  invFun y := (y 0,Match.tail y)
  left_inv x := by simp [Match.tail_cons,Match.cons_zero]
  right_inv := Match.cons_tail

def link (e : H × A ≃ E) (C : Matrix I H ℝ) (D : Matrix (Tape I n) A ℝ) :
    Matrix (Tape I (n+1)) E ℝ :=
  (kronecker C D).submatrix (prependSlot I n).symm e.symm

theorem link_entry (e : H × A ≃ E) (C : Matrix I H ℝ) (D : Matrix (Tape I n) A ℝ)
    (y : Tape I (n+1)) (z : H × A) :
    link e C D y (e z) = C (y 0) z.1 * D (Match.tail y) z.2 := by
  rw [link,submatrix_apply,e.symm_apply_apply]
  rfl

theorem link_diff (e : H × A ≃ E) (C C' : Matrix I H ℝ) (D D' : Matrix (Tape I n) A ℝ) :
    link e C D - link e C' D' = link e (C-C') D + link e C' (D-D') := by
  ext y z
  obtain ⟨w,rfl⟩ := e.surjective z
  simp only [Matrix.sub_apply,Matrix.add_apply,link_entry]
  ring

variable [Fintype E] [Fintype H] [Fintype A]

theorem link_change (e : H × A ≃ E) (C : Matrix I H ℝ) (D : Matrix (Tape I n) A ℝ)
    (U : Matrix E E ℝ) (X : Matrix H H ℝ) (Y : Matrix A A ℝ)
    (he : ∀ u v : H × A, U (e u) (e v) = X u.1 v.1 * Y u.2 v.2) :
    link e C D * U = link e (C * X) (D * Y) := by
  ext y z
  obtain ⟨w,rfl⟩ := e.surjective z
  rw [link_entry, Matrix.mul_apply, ← e.sum_comp (fun q => link e C D y q * U q (e w)),
    Fintype.sum_prod_type, Matrix.mul_apply,Matrix.mul_apply,sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [link_entry, he]
  dsimp only
  ring

theorem link_eq (e : H × A ≃ E) (C : Matrix I H ℝ) (D : Matrix (Tape I n) A ℝ)
    (x : E → ℝ) (y : Tape I (n+1)) :
    (link e C D *ᵥ x) y =
    (kronecker C D *ᵥ fun q => x (e q)) ((prependSlot I n).symm y) := by
  change (∑ q, link e C D y q * x q) = _
  rw [← e.sum_comp (fun q => link e C D y q * x q)]
  simp only [link_entry]
  rfl

theorem link_apply (e : H × A ≃ E) (C : Matrix I H ℝ) (D : Matrix (Tape I n) A ℝ)
    (x : E → ℝ) (i : I) (y : Tape I n) :
    (link e C D *ᵥ x) (Match.cons i y) =
    ∑ h, C i h * (D *ᵥ fun j => x (e (h,j))) y := by
  rw [link_eq]
  change (kronecker C D *ᵥ fun q => x (e q)) ((prependSlot I n).symm ((prependSlot I n) (i,y))) = _
  rw [symm_apply_apply,kron_apply]
  rfl

variable [Fintype I]

theorem link_en (e : H × A ≃ E) (C : Matrix I H ℝ) (D : Matrix (Tape I n) A ℝ)
    (x : E → ℝ) :
    en (link e C D *ᵥ x) = en (kronecker C D *ᵥ fun q => x (e q)) := by
  rw [funext (link_eq e C D x)]
  exact en_vec_equiv _ _

theorem Cost.link {C : Matrix I H ℝ} {D : Matrix (Tape I n) A ℝ} {c g : ℝ}
    (h : Cost C c) (h' : Cost D g) (hc : 0 ≤ c) (e : H × A ≃ E) :
    Cost (Square.link e C D) (c*g) := by
  intro x
  rw [link_en]
  exact (h.kron h' hc _).trans_eq (congrArg (c*g * ·) (en_vec_equiv e x))

end LogRank.Square
