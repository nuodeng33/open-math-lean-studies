module

public import StructureCompetition.BinaryForms.RadialUpper

/-! Second derivatives of absolute powers on the whole line, including zero in odd degree. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {f g l r : ℝ → ℝ}

theorem halfline_derivative (hl : ∀ x≤0, f x=l x) (hr : ∀ x≥0, f x=r x)
    (hdl : ∀ x≤0, HasDerivAt l (g x) x) (hdr : ∀ x≥0, HasDerivAt r (g x) x) (x : ℝ) :
    HasDerivAt f (g x) x := by
  have h₁ (hx : x≤0) : HasDerivWithinAt f (g x) (Iic 0) x :=
    (hdl x hx).hasDerivWithinAt.congr hl (hl x hx)
  have h₂ (hx : 0≤x) : HasDerivWithinAt f (g x) (Ici 0) x :=
    (hdr x hx).hasDerivWithinAt.congr hr (hr x hx)
  rcases lt_trichotomy x 0 with hx|hx|hx
  · exact (h₁ hx.le).hasDerivAt (Iic_mem_nhds hx)
  · exact ((h₁ hx.le).union (h₂ hx.ge)).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)
  exact (h₂ hx.le).hasDerivAt (Ici_mem_nhds hx)

def absPower (d : ℕ) (x : ℝ) := |x|^d

def absTangent (k : ℕ) (x : ℝ) := ((k:ℝ)+2)*x*|x|^k

theorem abs_power_first (k : ℕ) (x : ℝ) :
    HasDerivAt (absPower (k+2)) (absTangent k x) x := by
  refine halfline_derivative (g := absTangent k)
    (l := fun z => (-z)^(k+2)) (r := fun z => z^(k+2))
    (fun z hz => by rw [absPower,abs_of_nonpos hz])
    (fun z hz => by rw [absPower,abs_of_nonneg hz]) ?_ ?_ x
  · intro z hz
    convert ((hasDerivAt_id' z).neg.fun_pow (k+2)) using 1
    rw [absTangent,abs_of_nonpos hz,show k+2-1=k+1 by omega,pow_succ]
    rw [Pi.neg_apply]
    push_cast
    ring
  intro z hz
  convert ((hasDerivAt_id' z).fun_pow (k+2)) using 1
  rw [absTangent,abs_of_nonneg hz,show k+2-1=k+1 by omega,pow_succ]
  push_cast
  ring

theorem abs_power_second (k : ℕ) (x : ℝ) :
    HasDerivAt (absTangent k) (((k:ℝ)+2)*(k+1)*absPower k x) x := by
  refine halfline_derivative (g := fun z => ((k:ℝ)+2)*(k+1)*absPower k z)
    (l := fun z => -((k:ℝ)+2)*(-z)^(k+1)) (r := fun z => ((k:ℝ)+2)*z^(k+1))
    (fun z hz => by rw [absTangent,abs_of_nonpos hz,pow_succ];ring)
    (fun z hz => by rw [absTangent,abs_of_nonneg hz,pow_succ];ring) ?_ ?_ x
  · intro z hz
    convert ((hasDerivAt_id' z).neg.fun_pow (k+1)).const_mul (-((k:ℝ)+2)) using 1
    rw [absPower,abs_of_nonpos hz,Nat.add_sub_cancel]
    rw [Pi.neg_apply]
    push_cast
    ring
  intro z hz
  convert ((hasDerivAt_id' z).fun_pow (k+1)).const_mul ((k:ℝ)+2) using 1
  rw [absPower,abs_of_nonneg hz,Nat.add_sub_cancel]
  push_cast
  ring

end
end StructureCompetition.BinaryForms
