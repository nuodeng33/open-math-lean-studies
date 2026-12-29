import PencilTaylor
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

open Function Module PowerSeries
noncomputable section
namespace PencilRows

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    (D : Rule K V Unit) (E : Dual K V)

omit [CharZero K] in
theorem add_iter (n : ℕ) (x y : V) :
    (D.act ())^[n] (x+y) = (D.act ())^[n] x + (D.act ())^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,map_add,iterate_succ_apply',iterate_succ_apply']

def expAdd : V →+ PowerSeries K where
  toFun := expand D E
  map_zero' := by
    have h : ∀ n, (D.act ())^[n] 0 = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply',ih,map_zero]
    ext n
    simp [expand,h]
  map_add' x y := by
    ext n
    simp only [expand,coeff_mk,map_add,add_iter,add_div]

omit [CharZero K] in
theorem expAdd_eval (v : V) : expAdd D E v = expand D E v := rfl

theorem expAdd_flow : Evolves D E (expAdd D E) :=
  horizontal D E

variable (d : Derivation ℤ K K)

/-- The differential field alone as a connection of rank one. -/
def scalar : Rule K K Unit where
  act := fun _ => d.toLinearMap.toAddMonoidHom
  d := fun _ => d
  Leibniz := by
    intro i x y
    change d (x*y) = d x * y + x * d y
    rw [d.leibniz,smul_eq_mul,smul_eq_mul]
    ring

def baseJet : K →+ PowerSeries K := expAdd (scalar d) (LinearMap.id (R := K))

theorem shift_init (c : K) : constantCoeff (baseJet d c) = c :=
  (expAdd_flow (scalar d) (LinearMap.id (R := K))).1 c

theorem shift_diff (c : K) : derivative (baseJet d c) = baseJet d (d c) :=
  (expAdd_flow (scalar d) (LinearMap.id (R := K))).2 c

/-- Static initial evaluations give the full Taylor transport. -/
theorem semilinear (hd : ∀ a, D.d () a = d a) (a : K) (v : V) :
    expAdd D E (a • v) = baseJet d a * expAdd D E v := by
  have h := expAdd_flow D E
  ext n
  induction n generalizing a v with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, h.1, map_mul, h.1,shift_init,map_smul,smul_eq_mul]
  | succ m ih =>
    have hne : (↑m+1 : K) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    apply mul_right_cancel₀ hne
    rw [← coeff_derivative,← coeff_derivative,h.2,D.Leibniz,hd,map_add,map_add,
       derivative.leibniz,shift_diff,h.2,smul_eq_mul,smul_eq_mul,map_add,ih,ih,
       mul_comm (expAdd D E v),add_comm]

theorem jet_one : baseJet d 1 = 1 := by
  ext n
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff,shift_init,map_one]
  | succ m =>
    have h := shift_diff d 1
    rw [d.map_one_eq_zero, map_zero] at h
    have hl := congrArg (coeff m) h
    rw [coeff_derivative, map_zero] at hl
    have hne : (↑m+1 : K) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [(mul_eq_zero.mp hl).resolve_right hne]
    simp

def taylorMap : K →+* PowerSeries K :=
  { baseJet d with
    map_one' := jet_one d
    map_mul' := fun a b => semilinear (scalar d) (LinearMap.id (R := K)) d (fun _ => rfl) a b }

end PencilRows
end