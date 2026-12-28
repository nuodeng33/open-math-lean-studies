module

public import StructureCompetition.BinaryForms.BalanceLaw

/-! The critical value is the exact binomial residue sum from the sign-indexed formula in BINARY-BALANCE. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k j : ℕ}

theorem cis_one_iff (t : ℝ) : cis t=1 ↔ ∃ n : ℤ, t=n*(2*π) := by
  rw [cis,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,he⟩
    refine ⟨n,Complex.ofReal_injective ?_⟩
    apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast
    rw [he]
    ring
  rintro ⟨n,rfl⟩
  exact ⟨n,by push_cast;ring⟩

theorem cis_eq_iff (s t : ℝ) : cis s=cis t ↔ ∃ n : ℤ, s-t=n*(2*π) := by
  rw [←cis_one_iff,cis_sub,div_eq_one_iff_eq (cis_ne _)]

def residue (d k r j : ℕ) : Prop :=
  ∃ n : ℤ, (d:ℤ)-2*j=r*k+2*k*n

theorem mem_modes_residue (hk : 0<k) (r : ℕ) :
    j∈modes d k ((-1:ℝ)^r) ↔ j≤d ∧ residue d k r j := by
  rw [mem_modes,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
    ←cis_pi,←cis_mul,cis_eq_iff,residue]
  refine and_congr_right (fun _ => exists_congr (fun n => ?_))
  rw [mode,step]
  have hp : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  constructor
  · intro he
    field_simp at he
    have hv : (d:ℝ)-2*j=r*k+2*k*n := by
      linarith only [he]
    exact_mod_cast hv
  intro he
  have hv : (d:ℝ)-2*j=r*k+2*k*n := by exact_mod_cast he
  field_simp
  linarith only [hv]

open Classical in
theorem critical_residue (hk : 0<k) (r : ℕ) :
    criticalValue d k ((-1:ℝ)^r) =
      (∑ j∈(Finset.range (d+1)).filter (residue d k r), (d.choose j:ℝ))/2^d := by
  have h : modes d k ((-1:ℝ)^r)=(Finset.range (d+1)).filter (residue d k r) := by
    ext j
    rw [mem_modes_residue hk,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  rw [criticalValue,modeMass,h]

end
end StructureCompetition.BinaryForms
