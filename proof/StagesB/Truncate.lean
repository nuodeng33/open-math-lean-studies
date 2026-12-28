module

public import StagesB.BiJet
public import StagesB.Support

/-! Truncation at the two square-zero parameters is multiplicative,
including both cross-products. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial
noncomputable section
set_option maxHeartbeats 1200000

variable {R : Type} [CommRing R]

lemma mul_zero_row (p q : R[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b)]
  simp

lemma mul_one_row (p q : R[X]) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1 + p.coeff 1*q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b)]
  simp [Finset.sum_range_succ]

def truncate : Two R →+* D₂ R where
  toFun p := quad ((p.coeff 0).coeff 0) ((p.coeff 1).coeff 0)
    ((p.coeff 0).coeff 1) ((p.coeff 1).coeff 1)
  map_zero' := by apply quad_ext <;> simp
  map_one' := by apply quad_ext <;> simp [coeff_one]
  map_add' p q := by apply quad_ext <;> simp
  map_mul' p q := by
    apply quad_ext <;> simp only [p₀_mul,p₁_mul,p₂_mul,p₃_mul,
      p₀_quad,p₁_quad,p₂_quad,p₃_quad,mul_zero_row,mul_one_row,coeff_add]

def asConstant : D₂ R →+* D₂ R[X] := transform C 1 1

lemma asConstant_eq (a b c d : R) :
    asConstant (quad a b c d) = quad (C a) (C b) (C c) (C d) := by
  apply quad_ext <;> simp [asConstant,transform]

def inject : Two R →+* D₂ R[X] := asConstant.comp truncate

lemma inject_eq (p : Two R) :
    inject p = quad (C ((p.coeff 0).coeff 0)) (C ((p.coeff 1).coeff 0))
      (C ((p.coeff 0).coeff 1)) (C ((p.coeff 1).coeff 1)) :=
  asConstant_eq ..

def jet : (Two R)[X] →+* D₂ R[X] := eval₂RingHom (inject (R := R)) (embed (X : R[X]))

lemma jet_C (p : Two R) : jet (C p) = inject p := by simp [jet]

lemma jet_X : jet (X : (Two R)[X]) = embed X := by simp [jet]

lemma p_embed_mul (q : D₂ R) (a : R) :
    q * embed a = quad (p₀ q*a) (p₁ q*a) (p₂ q*a) (p₃ q*a) := by
  change q * quad a 0 0 0 = _
  apply quad_ext <;> simp

end
end MultiplicationBudget.StagesB
