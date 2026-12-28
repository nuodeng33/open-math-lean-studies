module

public import StructureCompetition.ThreeShared.Forced

/-! Normalize the moving quartic without changing the available subspace. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

lemma quartic_strip {S : Reg} (incl : first ≤ S) {p : ℝ[X]} (hp : p ∈ S)
    (hd : p.natDegree ≤ 4) (hn : p.coeff 4 ≠ 0) : tilted (p.coeff 3 / p.coeff 4) ∈ S := by
  let lo := (p.coeff 0) • (1 : ℝ[X]) + (p.coeff 1) • (X:ℝ[X]) + (p.coeff 2) • (X^2:ℝ[X])
  have hlo : lo ∈ S := by
    have one : (1:ℝ[X]) ∈ first := old_mem initial_one
    have x : (X:ℝ[X]) ∈ first := old_mem initial_X
    have xx : (X^2:ℝ[X]) ∈ first := new_mem _ _
    exact incl (first.add_mem (first.add_mem (first.smul_mem _ one) (first.smul_mem _ x))
      (first.smul_mem _ xx))
  have he : p = lo + (p.coeff 3) • X^3 + (p.coeff 4) • X^4 := by
    simpa [lo,Finset.sum_range_succ,smul_eq_C_mul] using
      (p.as_sum_range_C_mul_X_pow' (show p.natDegree < 5 by omega))
  have sub := S.sub_mem hp hlo
  rw [he,add_assoc,add_sub_cancel_left] at sub
  have heq := S.smul_mem (p.coeff 4)⁻¹ sub
  rw [smul_add,smul_smul,inv_smul_smul₀ hn,← div_eq_inv_mul,smul_eq_C_mul,add_comm] at heq
  exact heq

lemma step_span {i : ℕ} {U S : Reg} (hu : Program initial i U)
    (h : Program U 1 S) (ru : finrank ℝ U = i+2) (rs : finrank ℝ S = i+3)
    {p : ℝ[X]} (hp : p ∈ S) (hn : p ∉ U) : S = augment U p := by
  let := program_finite hu
  let := program_finite h
  apply Eq.symm
  apply eq_of_le_of_finrank_le (augment_le (program_contains h) hp)
  rw [rank_augment hn,ru,rs]

namespace Aligned

variable {k : ℕ} {S : Reg} (D : Aligned k S)

theorem quartic :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, D.layer 2 n = drift (τ n) := by
  have h : (X^4:ℝ[X]) ∈ limits (D.layer 2) := by rw [D.limit_E]; exact early_X4
  obtain ⟨p,hp,he⟩ := h
  have h4 : Tendsto (fun n => (p n).coeff 4) atTop (𝓝 1) := by simpa using hp 4
  have h3 : Tendsto (fun n => (p n).coeff 3) atTop (𝓝 0) := by simpa using hp 3
  let τ (n : ℕ) := (p n).coeff 3 / (p n).coeff 4
  refine ⟨τ,by simpa only [τ,zero_div] using! h3.div h4 one_ne_zero,?_⟩
  filter_upwards [he,h4.eventually_ne one_ne_zero] with n hn hne
  have incl := program_contains (D.next 1 (by omega) n)
  rw [D.first_eq] at incl
  have hs : tilted (τ n) ∈ D.layer 2 n :=
    quartic_strip incl hn (program_degree (D.runs 2 (by omega) n) _ hn) hne
  have out : tilted (τ n) ∉ D.layer 1 n := by
    apply above_bound (program_degree (D.runs 1 (by omega) n))
    have hd : (tilted (τ n)).natDegree = 4 := by unfold tilted; compute_degree!
    rw [hd]; decide
  have eq := step_span (D.runs 1 (by omega) n) (D.next 1 (by omega) n)
    (D.ranks 1 (by omega) n) (D.ranks 2 (by omega) n) hs out
  rwa [D.first_eq] at eq

end Aligned

end
end StructureCompetition.ThreeShared
