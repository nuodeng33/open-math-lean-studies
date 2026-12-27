module

public import StructureCompetition.PencilSelection.TenRows

/-!
# Reconstruct the actual reduced basis from the prescribed pair

PAIR-OBSTRUCTION.md §4. Match the ten coefficients against the two
leading columns. The reconstruction involves division only by two,
so even a vanishing octic residue causes no singularity.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {H T f g p : ℝ[X]} {j : ℝ} {n : ℕ}

theorem aligned_remainder (h : p ∈ alignedRows 4 0) (hn : n = 15 ∨ 16 < n) :
    p.coeff n = 0 := by
  obtain ⟨hd,he⟩ := aligned_iff.mp h
  rcases hn with rfl|hl
  · simpa only [mul_zero,zero_mul] using he
  exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hl)

theorem ReducedBasis.read_ten (h : ReducedBasis H T)
    (hf : f-T*T-C j*(T*H) ∈ alignedRows 4 0) (hg : g-T*H ∈ alignedRows 4 0) :
    tenRows f g = (basisRows H T j).encode := by
  have ef (k : ℕ) (hk : k = 15 ∨ 16 < k) :
      f.coeff k = (T*T).coeff k + j*(T*H).coeff k := by
    have he := aligned_remainder hf hk
    rw [coeff_sub,coeff_sub,coeff_C_mul] at he
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he)
  have eg (k : ℕ) (hk : k = 15 ∨ 16 < k) : g.coeff k = (T*H).coeff k := by
    have he := aligned_remainder hg hk
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  have high (k : ℕ) (hk : 20 < k) : (T*H).coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le.trans (Nat.add_le_add h.tdeg h.hdeg)).trans_lt hk)
  simp only [tenRows,basisRows,BasisData.encode,ef 22 (by decide),ef 21 (by decide),
    ef 19 (by decide),ef 20 (by decide),ef 18 (by decide),ef 17 (by decide),ef 15 (by decide),
    eg 18 (by decide),eg 17 (by decide),eg 15 (by decide),high 22 (by decide),high 21 (by decide),
    h.tt_22,h.tt_21,h.tt_20,h.tt_19,h.tt_18,h.tt_17,h.tt_15,
    h.th_20,h.th_19,h.th_18,h.th_17,h.th_15,mul_zero,mul_one,add_zero,add_comm j]

theorem ReducedBasis.octic_eq (h : ReducedBasis H T) (j : ℝ) : (basisRows H T j).octic = H := by
  obtain ⟨h₄,h₂,h₁,h₀⟩ := h.zero8
  conv_rhs => rw [H.as_sum_range_C_mul_X_pow' (n := 9) (h.hdeg.trans_lt (by decide))]
  simp only [basisRows,BasisData.octic,Finset.sum_range_succ,Finset.sum_range_zero,
    h.top8,h.seventh,h₄,h₂,h₁,h₀,C_0,map_one,zero_mul,zero_add,add_zero]
  ring

theorem ReducedBasis.twelve_eq (h : ReducedBasis H T) (j : ℝ) : (basisRows H T j).twelve = T := by
  obtain ⟨h₄,h₂,h₁,h₀⟩ := h.zero12
  conv_rhs => rw [T.as_sum_range_C_mul_X_pow' (n := 13) (h.tdeg.trans_lt (by decide))]
  simp only [basisRows,BasisData.twelve,Finset.sum_range_succ,Finset.sum_range_zero,
    h.top12,h.eleventh,h.floor,h₄,h₂,h₁,h₀,C_0,map_one,zero_mul,zero_add,add_zero]
  ring

theorem ReducedBasis.recover (h : ReducedBasis H T) (hs : StandardPair f g)
    (hf : f ∈ basisSpace H T * basisSpace H T) (hg : g ∈ basisSpace H T * basisSpace H T) :
    recoveredH f g = H ∧ recoveredT f g = T := by
  obtain ⟨j,h₁,h₂⟩ := h.shape hs hf hg
  rw [recoveredH,recoveredT,h.read_ten h₁ h₂,BasisData.decode_encode]
  exact ⟨h.octic_eq j,h.twelve_eq j⟩

end
end StructureCompetition.PencilSelection
