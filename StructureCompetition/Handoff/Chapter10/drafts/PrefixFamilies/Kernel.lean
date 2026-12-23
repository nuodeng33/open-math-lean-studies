module

public import StructureCompetition.PrefixFamilies.Domain
public import StructureCompetition.PrefixFamilies.UpperRows

/-! PREFIX-CONTACT §5. An explicit regular point for the degree-22 image of every fixed prefix. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

def tune (θ : Parameters) := 1-θ.v*θ.w*(θ.w+1)^2
def pivot11 (θ : Parameters) : ℝ[X] :=
  X^11 + C (2*θ.w+1)*X^8 + C (tune θ)*X^3 + C (θ.u*tune θ)*X^2

theorem pivot_spec (θ : Parameters) :
    (pivot11 θ).Monic ∧ (pivot11 θ).natDegree = 11 := by
  have cap : (pivot11 θ).natDegree ≤ 11 := by unfold pivot11;compute_degree!
  have h : (pivot11 θ).coeff 11 = 1 := by
    simp only [pivot11,coeff_add,coeff_C_mul,coeff_X_pow]
    norm_num
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ cap h,
    natDegree_eq_of_le_of_coeff_ne_zero cap (h.trans_ne one_ne_zero)⟩

variable {θ : Parameters} {m n : ℝ[X]}

theorem mean_bound (hn : n ∈ space θ) (eq : pivot11 θ*m - S θ*n ∈ space θ) :
    m.natDegree ≤ 1 := by
  have bn : (S θ*n).natDegree ≤ 12 := natDegree_mul_le.trans
    (Nat.add_le_add (space_bound _ _ (S_mem θ)) (space_bound _ _ hn))
  have h := (natDegree_add_le _ _).trans
    (max_le ((space_bound _ _ eq).trans (by decide : 6 ≤ 12)) bn)
  rw [sub_add_cancel] at h
  by_cases hz : m = 0
  · simp [hz]
  rw [natDegree_mul (pivot_spec θ).1.ne_zero hz,(pivot_spec θ).2] at h
  omega

set_option maxHeartbeats 1200000 in
theorem kernel_rows (hn : n ∈ space θ) (zero : n.coeff 0 = 0)
    (eq : pivot11 θ*m - S θ*n ∈ space θ) :
    m.coeff 0 = 0 ∧ m.coeff 1 = 0 ∧ n.coeff 1 = 0 ∧ n.coeff 2 = 0 ∧
    n.coeff 4 = 0 ∧ n.coeff 5 = 0 ∧ n.coeff 6 = 0 := by
  have cap := mean_bound hn eq
  obtain ⟨hd,form⟩ := (mem_space θ).mp eq
  obtain ⟨bn,arm⟩ := (mem_space θ).mp hn
  have h12 := beyond hd (show 6 < 12 by decide)
  have h11 := beyond hd (show 6 < 11 by decide)
  have h10 := beyond hd (show 6 < 10 by decide)
  have h9 := beyond hd (show 6 < 9 by decide)
  have h8 := beyond hd (show 6 < 8 by decide)
  have h7 := beyond hd (show 6 < 7 by decide)
  simp only [missing,LinearMap.coe_mk,AddHom.coe_mk] at form arm
  simp (disch := decide) [pivot11,S,add_mul,mul_assoc,coeff_X_pow_mul',zero,beyond cap,
    beyond bn] at h12 h11 h10 h9 h8 h7 form
  have n6 : n.coeff 6 = m.coeff 1 := by linarith only [h12]
  have n5 : n.coeff 5 = m.coeff 0 := by linarith only [h11]
  have n4 : n.coeff 4 = 0 := by linarith only [h10]
  have n3 : n.coeff 3 = θ.v*m.coeff 0 + θ.w*m.coeff 1 := by
    rw [n4,n5,n6] at arm
    linarith only [arm]
  have m1 : m.coeff 1 = θ.v*m.coeff 0 := by
    rw [n3,n6] at h9
    linarith only [h9]
  have n2 : n.coeff 2 = (θ.w+1)*m.coeff 0 := by
    rw [n5] at h8
    linarith only [h8]
  have n1 : n.coeff 1 = 0 := by
    rw [n4] at h7
    linarith only [h7]
  have m0 : m.coeff 0 = 0 := by
    rw [n1,n2,n3,m1] at form
    unfold tune at form
    linarith only [form]
  simp only [n6,n5,n4,n2,n1,m1,m0,mul_zero,and_self]

theorem kernel_trivial (hn : n ∈ space θ) (zero : n.coeff 0 = 0)
    (eq : pivot11 θ*m - S θ*n ∈ space θ) : m = 0 ∧ n = 0 := by
  obtain ⟨m0,m1,n1,n2,n4,n5,n6⟩ := kernel_rows hn zero eq
  constructor
  · ext i
    rcases i with _|_|i
    · rw [m0,coeff_zero]
    · rw [m1,coeff_zero]
    exact (beyond (mean_bound hn eq) (by omega)).trans (coeff_zero _).symm
  have e := expansion θ hn
  simpa [zero,n1,n2,n4,n5,n6] using e

end
end StructureCompetition.PrefixFamilies
