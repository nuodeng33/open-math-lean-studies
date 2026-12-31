import TriangleRead

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I]

def adjoin (x : ℝ) (u : I → ℝ) : Option I → ℝ
  | none => x
  | some i => u i

def resid (r : ℝ) (u : I → ℝ) (d : I → I → ℝ) (E : Cube I) : Cube (Option I)
  | none, none, none => r
  | some i, none, none | none, some i, none | none, none, some i => u i
  | some i, some j, none | some i, none, some j | none, some i, some j => d i j
  | some i, some j, some k => E i j k

variable (r : ℝ) (u : I → ℝ) (d : I → I → ℝ) (E : Cube I)

theorem headMass :
    mass (resid r u d E none) = r^2+2*vMass u+mass d := by
  simp only [mass,resid,Fintype.sum_option,vMass,sum_add_distrib]
  ring

theorem rowTotal :
    ∑ i, mass (resid r u d E (some i)) = vMass u+2*mass d+energy E := by
  simp only [mass,resid,Fintype.sum_option,vMass,energy,sum_add_distrib]
  ring

theorem normResid :
    energy (resid r u d E) = r^2+3*vMass u+3*mass d+energy E := by
  unfold energy
  rw [Fintype.sum_option,headMass,rowTotal]
  unfold energy
  ring

theorem mixedRows (i : I) :
    gram (resid r u d E) none (some i) =
      r*u i+2*(∑ j, u j*d i j)+∑ j, ∑ k, d j k*E i j k := by
  simp only [gram, Fintype.sum_option,resid,sum_add_distrib]
  ring

theorem lowRows (i j : I) :
    gram (resid r u d E) (some i) (some j) =
      u i*u j+2*(∑ k, d i k*d j k)+gram E i j := by
  simp only [gram, Fintype.sum_option,resid,sum_add_distrib]
  ring

theorem normAdjoin (a : ℝ) (c : I → ℝ) : vMass (adjoin a c)=a^2+vMass c := by
  unfold vMass
  rw [Fintype.sum_option]
  rfl

theorem cubicAdjoin (a : ℝ) (c : I → ℝ) : cubic (adjoin a c)=a^3+cubic c := by
  unfold cubic
  rw [Fintype.sum_option]
  rfl

end TriangleReturn
