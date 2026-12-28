module

public import LogRank.FastInvCoupon
public import LogRank.FastInvPrefix

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I Z : Type} [Fintype I] [Fintype Z] {d h s k N : ℕ}

def block (P : Matrix I I ℝ) : Matrix (Option I) (Option I) ℝ := Matrix.of fun a b =>
  match a,b with
  | none,none => 1
  | some i,some j => P i j
  | _,_ => 0

theorem block_first (P : Matrix I I ℝ) (x : Option I → ℝ) : (block P *ᵥ x) none = x none := by
  simp [mulVec,dotProduct,Fintype.sum_option,block]

theorem block_tail (P : Matrix I I ℝ) (x : Option I → ℝ) (i : I) :
    (block P *ᵥ x) (some i) = (P *ᵥ fun j => x (some j)) i := by
  simp [mulVec,dotProduct,Fintype.sum_option,block]

theorem block_short {P : Matrix I I ℝ} (hp : Moment.Contractive P) :
    Moment.Contractive (block P) := by
  intro x
  have ht := hp (fun i => x (some i))
  rw [Moment.test] at ht ⊢
  simp only [dotProduct,Fintype.sum_option,block_first,block_tail] at ht ⊢
  exact add_le_add le_rfl ht

theorem block_cfirst (P : Matrix I I ℝ) (g : Option I → ℂ) :
    applyC (block P) g none = g none := by simp [applyC,Fintype.sum_option,block]

theorem block_ctail (P : Matrix I I ℝ) (g : Option I → ℂ) :
    (fun i => applyC (block P) g (some i)) = applyC P (light g) := by
  funext i
  simp [applyC,Fintype.sum_option,block,light]

variable (r : ℝ) (f : Coef Z d)

theorem lift_pre (G P : Op Z d) (s : ℕ) (g : Option (Key Z d) → ℂ) :
    poly (liftT r (G*P) f s) g = poly (liftT r G f s) (applyC (block P) g) := by
  rw [lift_as_series,lift_as_series,block_cfirst,block_ctail]
  have he : rd (G*P) (fun i => g (some i)) f = rd G (applyC P (light g)) f := by
    funext n
    rw [rd,rd,read_reshape,poly_matrix]
    rfl
  rw [he]

theorem doubled_bound {G H P : Op Z d} (he : G * P = H) (hp : Moment.Contractive P)
    (hk : s+h = k) (hn : k+k ≤ N) :
    (r^h)^4 * vsq N (doubled r G H f s h) ≤ energy r G f k N := by
  subst H
  apply le_trans _ (cuts_energy r G f hk hn)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [vsq,Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  unfold doubled ct jets
  simp only [lift_pre]
  exact (Form.mul (F := poly (liftT r G (cuts G f h x) s))
    (G := poly (liftT r G (cuts G f h y) s)) ⟨_,rfl⟩ ⟨_,rfl⟩).contract
      (by omega : s+s ≤ N) (block_short hp)

end LogRank.Square.Fast
