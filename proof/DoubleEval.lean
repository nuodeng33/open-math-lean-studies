module
public import DoubleChartKernel

@[expose] public section
namespace MF25.DoubleOrbit.Chart
variable {n : ℕ} {R : Type*} [CommRing R] (y : R) (z : Fin n → R)
@[simp] theorem ev_add (a b : Term n) : (a+b).ev y z = a.ev y z+b.ev y z := rfl
@[simp] theorem ev_mul (a b : Term n) : (a*b).ev y z = a.ev y z*b.ev y z := rfl
@[simp] theorem ev_pow (a : Term n) (k : ℕ) : (a^k).ev y z = (a.ev y z)^k := rfl
@[simp] theorem ev_neg (a : Term n) : (-a).ev y z = -a.ev y z := by change ((-1:ℤ):R)*_=_;simp
@[simp] theorem ev_sub (a b : Term n) : (a-b).ev y z = a.ev y z-b.ev y z := by change (a + -b).ev _ _ = _; simp [sub_eq_add_neg]
@[simp] theorem ev_num (k : ℕ) : (OfNat.ofNat k : Term n).ev y z = (k:R) := by change ((k:ℤ):R)=_;simp
@[simp] theorem ev_x : (Term.x : Term n).ev y z = y := rfl
@[simp] theorem ev_param (i : Fin n) : (Term.param i).ev y z = z i := rfl
@[simp] theorem ev_lit (i : ℤ) : (Term.lit i : Term n).ev y z = (i:R) := rfl
end MF25.DoubleOrbit.Chart
