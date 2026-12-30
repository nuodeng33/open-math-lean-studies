import TransitModulo

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}

abbrev Whole (D : Submodule ℤ V) := ℤ × D × ℤ

def vec (D : Submodule ℤ V) (x : V) (u : Whole D) : V := u.1 • x + u.2.1.val

theorem vec_add (u v : Whole D) :
    vec D x (u+v)=vec D x u+vec D x v := by
  change (u.1+v.1) • x + (u.2.1.val+v.2.1.val) = _
  unfold vec
  rw [add_smul,add_add_add_comm]

theorem vec_smul (t : ℤ) (u : Whole D) :
    vec D x (t • u)=t • vec D x u := by
  change (t*u.1) • x + t • u.2.1.val = _
  unfold vec
  rw [smul_add,smul_smul]

def lattice (Q : Form ℤ V) (D : Submodule ℤ V) (x : V) (m : ℤ) :
    Form ℤ (Whole D) where
  q u := Q.q (vec D x u) - m*u.1*u.2.2
  b u v := Q.b (vec D x u) (vec D x v) - m*(u.1*v.2.2+v.1*u.2.2)
  sum u v := by rw [vec_add,Q.sum]; simp only [Prod.fst_add,Prod.snd_add]; ring
  hom a u := by rw [vec_smul,Q.hom]; simp only [Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul,Int.cast_id]; ring
  sym u v := by rw [Q.sym]; ring
  add u v w := by rw [vec_add,Q.add]; simp only [Prod.fst_add,Prod.snd_add]; ring
  mul a u v := by rw [vec_smul,Q.mul]; simp only [Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul,Int.cast_id]; ring

end Transit
