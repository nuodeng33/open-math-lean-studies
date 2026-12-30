import TransitCollapse

namespace Transit.Exact

variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {x e f u v w y t : V} {m n k : ℤ}

/-- The integral orthogonal complement of two vectors. -/
def orth (Q : Form ℤ V) (e f : V) : Submodule ℤ V where
  carrier := {t | Q.b t e = 0 ∧ Q.b t f = 0}
  add_mem' := by
    rintro a b ⟨ha,ga⟩ ⟨hb,gb⟩
    exact ⟨by rw [Q.add,ha,hb,add_zero], by rw [Q.add,ga,gb,add_zero]⟩
  zero_mem' := by
    have h (g : V) : Q.b 0 g = 0 := by simpa using Q.mul 0 e g
    exact ⟨h e,h f⟩
  smul_mem' := by
    rintro a t ⟨ht,gt⟩
    exact ⟨by rw [Q.mul,ht,mul_zero], by rw [Q.mul,gt,mul_zero]⟩

/-- Two hyperbolic planes perpendicular to each other in the ambient lattice. -/
structure Frame (Q : Form ℤ V) (e f u v : V) : Prop where
  ef : pairs Q e f
  uv : pairs Q u v
  uo : u ∈ orth Q e f
  vo : v ∈ orth Q e f

/-- Value of the pairing after moving the first isotropic vector. -/
def evalAt (Q : Form ℤ V) (x e f t : V) : ℤ :=
  Q.b x e + Q.b x t - Q.q t * Q.b x f

end Transit.Exact
