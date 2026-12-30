import TransitPlane
import Mathlib.Algebra.Module.Submodule.Basic

namespace Transit
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {Q : Form k V} {D : Submodule k V} {x n y : V}

def good (Q : Form k V) (D : Submodule k V) (x : V) : Prop :=
  ∃ n ∈ D, Q.q (x+n)=0 ∧ ∃ y ∈ D, Q.b (x+n) y≠0

def anywhere (Q : Form k V) (D : Submodule k V) (x : V) : Prop :=
  ∃ (t : k) (n : V), n ∈ D ∧ Q.q (t • x+n)=0 ∧
    (Q.b (t • x+n) x≠0 ∨ ∃ y ∈ D, Q.b (t • x+n) y≠0)

theorem at_one (h : good Q D x) : anywhere Q D x := by
  obtain ⟨n,hn,hq,hd⟩ := h
  exact ⟨1,n,hn,by simpa only [one_smul] using hq,
      Or.inr (by simpa only [one_smul] using hd)⟩

theorem at_origin (hn : n ∈ D) (hq : Q.q n=0)
    (hy : y ∈ D) (h : Q.b n y≠0) (x : V) : good Q D x := by
  let z := (Q.b n y)⁻¹ • y
  have hz : z ∈ D := D.smul_mem _ hy
  have he : Q.b n z=1 := by
    unfold z
    rw [b_mul,inv_mul_cancel₀ h]
  have hp := adjust Q n z hq he
  have hf : z+(-Q.q z) • n ∈ D := D.add_mem hz (D.smul_mem _ hn)
  obtain ⟨a,b,ha,hb⟩ := paired_translate Q hp x
  exact ⟨_,D.add_mem (D.smul_mem a hn) (D.smul_mem b hf),
    ha,_,hf,hb ▸ one_ne_zero⟩

end Transit
