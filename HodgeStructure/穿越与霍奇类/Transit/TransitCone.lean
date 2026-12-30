import TransitReturn
import Mathlib.Algebra.Module.Prod

namespace Transit

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (Q : Form k V) (D : Submodule k V) (x : V)

abbrev Extension (D : Submodule k V) := k × D × k

def collapse (u : Extension D) : V := u.1 • x + u.2.1.val

theorem collapse_add (u v : Extension D) :
    collapse D x (u+v)=collapse D x u+collapse D x v := by
  change (u.1+v.1) • x + (u.2.1.val+v.2.1.val) = _
  unfold collapse
  rw [add_smul,add_add_add_comm]

theorem collapse_smul (t : k) (u : Extension D) :
    collapse D x (t • u)=t • collapse D x u := by
  change (t*u.1) • x + t • u.2.1.val = _
  unfold collapse
  rw [smul_add,smul_smul]

def extended : Form k (Extension D) where
  q u := Q.q (collapse D x u)
  b u v := Q.b (collapse D x u) (collapse D x v)
  sum u v := by rw [collapse_add,Q.sum]
  hom a u := by rw [collapse_smul,Q.hom]
  sym u v := Q.sym _ _
  add u v w := by rw [collapse_add,Q.add]
  mul a u v := by rw [collapse_smul,Q.mul]

end Transit
