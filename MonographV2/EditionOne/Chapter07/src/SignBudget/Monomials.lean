module

public import SignBudget.Reduce

@[expose] public section

set_option autoImplicit false
open scoped Polynomial Matrix
noncomputable section
namespace SignBudget.Pencil

open Matrix
variable {d r : ℕ} {R S : Type} [CommRing R] [CommRing S]

def probe (d : ℕ) (z : Fin r → R) : Grid d r → R :=
  fun b => monomialValue z (code b)

namespace Rules

variable (P : Rules d r) (w : Fin r → Word r → R)

/-- The fixed-size multiplication matrix of a monomial. -/
def action (a : Word r) : Square d r R :=
  Matrix.of fun i j => P.nf w (a + code j) i

theorem action_nf (a b : Word r) : P.action w a *ᵥ P.nf w b = P.nf w (a+b) := by
  induction b using (measure (fun b : Word r => b.degree)).wf.induction with
  | h b ih =>
    by_cases hb : (outside d b).Nonempty
    · let i := (outside d b).min' hb
      have hi : unitWord i d ≤ b := pick_le hb
      rw [P.nf_any w b i hi,P.nf_any w (a+b) i (hi.trans le_add_self),mulVec_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsub : a+b-unitWord i d = a+(b-unitWord i d) := by
        ext j
        have := hi j
        simp only [add_apply,Finsupp.tsub_apply]
        omega
      rw [mulVec_smul,ih _ (P.decrease hi u),hsub,add_assoc]
    · rw [nf, dite_eq_right hb, mulVec_single_one]
      change P.nf w (a+code (inside b hb)) = _
      rw [show code (inside b hb) = b by ext; rfl]

theorem action_add (a b : Word r) :
    P.action w a * P.action w b = P.action w (a+b) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec, mulVec_single_one, mulVec_single_one]
  change P.action w a *ᵥ P.nf w (b+code j) = P.nf w (a+b+code j)
  rw [action_nf,add_assoc]

theorem action_zero : P.action w 0 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [one_mulVec,mulVec_single_one]
  change P.nf w (0+code j) = _
  rw [zero_add,nf_small]

theorem action_comm (a b : Word r) :
    Commute (P.action w a) (P.action w b) := by
  show _ * _ = _ * _
  rw [action_add,action_add,add_comm]

theorem nf_map (φ : R →+* S) (a : Word r) :
    φ ∘ P.nf w a = P.nf (fun i u => φ (w i u)) a := by
  induction a using (measure (fun a : Word r => a.degree)).wf.induction with
  | h a ih =>
    by_cases ha : (outside d a).Nonempty
    · let i := (outside d a).min' ha
      have hi : unitWord i d ≤ a := pick_le ha
      rw [P.nf_any w a i hi,P.nf_any _ a i hi]
      ext j
      simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        map_sum,map_mul]
      exact Finset.sum_congr rfl fun u _ =>
        congrArg (φ (w i u.val) * ·) (congrFun (ih _ (P.decrease hi u)) j)
    · rw [nf,dite_eq_right ha,nf,dite_eq_right ha]
      ext j
      simp [Pi.single_apply,apply_ite φ]

theorem action_map (φ : R →+* S) (a : Word r) :
    (P.action w a).map φ = P.action (fun i u => φ (w i u)) a := by
  ext i j
  exact congrFun (P.nf_map w φ (a+code j)) i

def solves (z : Fin r → R) : Prop :=
  ∀ i, z i ^ d = ∑ u : ↥(P.support i), w i u.val * monomialValue z u.val

theorem nf_value {z : Fin r → R} (h : P.solves w z) (a : Word r) :
    probe d z ⬝ᵥ P.nf w a = monomialValue z a := by
  induction a using (measure (fun a : Word r => a.degree)).wf.induction with
  | h a ih =>
    by_cases ha : (outside d a).Nonempty
    · let i := (outside d a).min' ha
      have hi : unitWord i d ≤ a := pick_le ha
      rw [P.nf_any w a i hi,dotProduct_sum]
      calc
        _ = monomialValue z (a-unitWord i d) *
            ∑ u : ↥(P.support i), w i u.val * monomialValue z u.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [dotProduct_smul, ih _ (P.decrease hi u), value_add,smul_eq_mul]
          ring
        _ = _ := by
          rw [← h i, ← value_unit z i d, ← value_add,tsub_add_cancel_of_le hi]
    · rw [nf,dite_eq_right ha,dotProduct_single_one]
      rfl

theorem action_eigen {z : Fin r → R} (h : P.solves w z) (a : Word r) :
    (probe d z) ᵥ* P.action w a = monomialValue z a • probe d z := by
  ext j
  rw [vecMul_apply]
  change probe d z ⬝ᵥ P.nf w (a+code j) = monomialValue z a * monomialValue z (code j)
  rw [nf_value _ _ h,value_add]

/-- Linear extension from monomials to a real polynomial. -/
def polyAction (φ : ℝ →+* R) (F : Form r) : Square d r R :=
  ∑ a ∈ F.support, φ (F.coeff a) • P.action w a

theorem poly_eigen (φ : ℝ →+* R) (F : Form r) {z : Fin r → R} (h : P.solves w z) :
    probe d z ᵥ* P.polyAction w φ F = MvPolynomial.eval₂ φ z F • probe d z := by
  rw [polyAction, vecMul_sum,MvPolynomial.eval₂_eq',Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vecMul_smul,action_eigen _ _ h,smul_smul]
  rfl

theorem poly_map (φ : ℝ →+* R) (ψ : R →+* S) (F : Form r) :
    (P.polyAction w φ F).map ψ = P.polyAction (fun i u => ψ (w i u)) (ψ.comp φ) F := by
  ext i j
  simp only [polyAction,Matrix.map_apply,Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul,map_sum,map_mul,RingHom.comp_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (ψ (φ (F.coeff a)) * ·) (congrArg (fun A => A i j) (action_map P w ψ a))

theorem poly_comm (φ : ℝ →+* R) (F : Form r) (a : Word r) :
    Commute (P.action w a) (P.polyAction w φ F) := by
  show _ * _ = _ * _
  rw [polyAction, Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,action_add,action_add,add_comm]

end Rules
end SignBudget.Pencil
