import TransitAffine
import Mathlib.Algebra.Module.Submodule.Basic

namespace Transit
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {Q : Form k V} {D : Submodule k V} {x n y : V}

theorem radial (hn : n ∈ D) (hq : Q.q n=0) (h : Q.b n x≠0) : good Q D x := by
  let a := -Q.q x*(Q.b n x)⁻¹
  refine ⟨_, D.smul_mem a hn,?_, n, hn,?_⟩
  · rw [pencil,hq,Q.sym x, mul_zero,add_zero]
    unfold a
    rw [mul_assoc,inv_mul_cancel₀ h,mul_one,add_neg_cancel]
  · rw [Q.add,Q.mul,diagonal,hq,mul_zero,mul_zero,add_zero,Q.sym x]
    exact h

theorem affine_change {t : k} (ht : t≠0) (hn : n ∈ D)
    (hq : Q.q (t • x+n)=0) (hy : y ∈ D) (hd : Q.b (t • x+n) y≠0) :
    good Q D x := by
  have he : x+t⁻¹ • n=t⁻¹ • (t • x+n) := by
    rw [smul_add,smul_smul,inv_mul_cancel₀ ht,one_smul]
  refine ⟨_,D.smul_mem t⁻¹ hn,?_,y,hy,?_⟩
  · rw [he,Q.hom,hq,mul_zero]
  · rw [he,Q.mul]
    exact mul_ne_zero (inv_ne_zero ht) hd

theorem find_column {t : k} (ht : t≠0) (hq : Q.q (t • x+n)=0)
    (hd : Q.b (t • x+n) x≠0) : Q.b (t • x+n) n≠0 := by
  intro h
  have e := diagonal Q (t • x+n)
  rw [hq,b_add Q _ (t • x),b_mul,h,add_zero,mul_zero] at e
  exact (mul_ne_zero ht hd) e

end Transit
