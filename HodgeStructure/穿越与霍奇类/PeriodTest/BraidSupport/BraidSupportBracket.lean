import BraidSupportPair

namespace BraidSupport
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def E (Q : Pairing V) (v : V) : Module.End ℚ V := (Q.form v).smulRight v

def F (Q : Pairing V) (u v : V) : Module.End ℚ V :=
  (Q.form u).smulRight v + (Q.form v).smulRight u

theorem E_val (Q : Pairing V) (v x : V) : E Q v x = Q.form v x • v := rfl

theorem F_val (Q : Pairing V) (u v x : V) :
    F Q u v x = Q.form u x • v + Q.form v x • u := rfl

theorem F_swap (Q : Pairing V) (u v : V) : F Q u v = F Q v u := by
  exact add_comm _ _

theorem F_self (Q : Pairing V) (u : V) : F Q u u = (2 : ℚ) • E Q u := by
  rw [two_smul]
  rfl

theorem bracket_E (Q : Pairing V) (u v : V) :
    E Q u * E Q v - E Q v * E Q u = Q.form u v • F Q u v := by
  ext x
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, E_val, map_smul,
    LinearMap.smul_apply, F_val]
  rw [Q.flip v u]
  module

theorem bracket_F (Q : Pairing V) (x u v : V) :
    E Q x * F Q u v - F Q u v * E Q x =
      Q.form x u • F Q x v + Q.form x v • F Q x u := by
  ext y
  simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, E_val,
    F_val, map_add, map_smul, LinearMap.smul_apply]
  rw [Q.flip u x, Q.flip v x]
  module

end
end BraidSupport
