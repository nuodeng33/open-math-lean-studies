module

public import StructureCompetition.PencilSelection.OrdinaryOutput

/-!
# Finite-dimensional coordinates for trial pairs and terminal corrections

PAIR-OBSTRUCTION.md §5. All trial maps are defined on the full
coefficient space, even away from polynomial incidence. They read
the entire input polynomial whenever its degree is at most 64.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev TrialSpace := Ambient × Ambient
abbrev Response := Ambient × (Fin 65 → Ambient)

def unpack (x : Ambient) : ℝ[X] := ∑ i : Fin 65, C (x i)*X^i.val

def packed (p q : ℝ[X]) : TrialSpace := (coefficients p,coefficients q)

def upper (x : TrialSpace) := unpack x.1
def lower (x : TrialSpace) := unpack x.2

def response (x : TrialSpace) : Response :=
  (coefficients (trialProduct (upper x) (lower x)),
    fun i => coefficients (trialRetraction (upper x) (lower x) (X^i.val)))

def applyResponse (r : Response) (z : Ambient) :=
  r.1 + ∑ i : Fin 65, z i • r.2 i

variable {f g z : ℝ[X]}

theorem unpack_coefficients (h : f.natDegree ≤ 64) : unpack (coefficients f) = f := by
  change (∑ i : Fin 65, C (f.coeff i.val)*X^i.val) = f
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i)*X^i) 65]
  exact (f.as_sum_range_C_mul_X_pow' (by omega)).symm

theorem coeff_unpack (x : Ambient) (n : ℕ) :
    (unpack x).coeff n = if h : n < 65 then x ⟨n,h⟩ else 0 := by
  rw [← lcoeff_apply,unpack,map_sum]
  simp only [lcoeff_apply,coeff_C_mul,coeff_X_pow]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨n,h⟩ : Fin 65)]
    · simp
    · intro i _ hi
      have hn : i.val ≠ n := fun e => hi (Fin.ext e)
      simp [Ne.symm hn]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro i _
    have hn : i.val ≠ n := by omega
    simp [Ne.symm hn]

theorem upper_packed (h : f.natDegree ≤ 64) (g : ℝ[X]) : upper (packed f g) = f :=
  unpack_coefficients h

theorem lower_packed (h : g.natDegree ≤ 64) (f : ℝ[X]) : lower (packed f g) = g :=
  unpack_coefficients h

theorem response_eq (x : TrialSpace) (z : Ambient) :
    applyResponse (response x) z = coefficients (trialProduct (upper x) (lower x) +
      trialRetraction (upper x) (lower x) (unpack z)) := by
  simp only [applyResponse,response,unpack,map_add,map_sum,← smul_eq_C_mul,map_smul]

theorem response_packed (hf : f.natDegree ≤ 64) (hg : g.natDegree ≤ 64) (hz : z.natDegree ≤ 64) :
    applyResponse (response (packed f g)) (coefficients z) =
    coefficients (trialProduct f g + trialRetraction f g z) := by
  rw [response_eq,upper_packed hf,lower_packed hg,unpack_coefficients hz]

theorem RawPencil.response_value (Q : RawPencil) (hz : z ∈ Q.old) :
    applyResponse (response (packed Q.f Q.g)) (coefficients z) = coefficients (Q.f*Q.g+z) := by
  rw [response_packed (Q.degree_first.trans_le (by decide)) (Q.degree_second.trans_le (by decide))
    ((Q.old_bound _ hz).trans (by decide)),Q.trial hz]

end
end StructureCompetition.PencilSelection
