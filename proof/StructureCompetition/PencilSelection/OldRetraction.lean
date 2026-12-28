module

public import StructureCompetition.PencilSelection.PairObstruction

/-!
# A polynomial linear retraction onto the recovered prefix

PAIR-OBSTRUCTION.md §5. The reduced basis from equation (7a) has
six fixed pivot rows. Interpolating those rows gives a retraction
linear in the terminal readout and polynomial in both normalized
factors. This avoids a Gram matrix inverse.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def retraction (H T : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (lcoeff ℝ 4).smulRight (X^4) + (lcoeff ℝ 2).smulRight (X^2) +
  (lcoeff ℝ 1).smulRight X + (lcoeff ℝ 0).smulRight 1 +
  (lcoeff ℝ 8).smulRight H + (lcoeff ℝ 12).smulRight T

def prefixRetraction (F G : ℝ[X]) := retraction (recoveredH F G) (recoveredT F G)

variable {H T z F G : ℝ[X]} {P : Prefix}

theorem retraction_apply (H T z : ℝ[X]) :
    retraction H T z = C (z.coeff 4)*X^4 + C (z.coeff 2)*X^2 + C (z.coeff 1)*X +
      C (z.coeff 0) + C (z.coeff 8)*H + C (z.coeff 12)*T := by
  simp only [retraction,LinearMap.add_apply,LinearMap.smulRight_apply,lcoeff_apply,
    smul_eq_C_mul,mul_one]

theorem retraction_mem (H T z : ℝ[X]) : retraction H T z ∈ basisSpace H T := by
  rw [retraction_apply]
  have he := clearEarly_mem z
  rw [clearEarly,sub_sub_cancel] at he
  exact (basisSpace H T).add_mem (old_mem ((augment early H).add_mem (old_mem he)
    (mul_C_mem _ (new_mem _ _)))) (mul_C_mem _ (new_mem _ _))

theorem retraction_early (H T : ℝ[X]) (hz : z ∈ early) : retraction H T z = z := by
  rw [← aligned_one,aligned_iff] at hz
  have hc : z.coeff 3 = 0 := by simpa only [mul_zero,zero_mul] using hz.2
  have hd : z.natDegree ≤ 4 := hz.1
  conv_rhs => rw [z.as_sum_range_C_mul_X_pow' (n := 5) (by omega)]
  simp only [retraction_apply,Finset.sum_range_succ,Finset.sum_range_zero,hc,
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4 < 8)),
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4 < 12)),C_0,zero_mul]
  ring

theorem ReducedBasis.retraction_fixed (h : ReducedBasis H T) (hz : z ∈ basisSpace H T) :
    retraction H T z = z := by
  have hh : retraction H T H = H := by
    obtain ⟨h₄,h₂,h₁,h₀⟩ := h.zero8
    simp [retraction_apply,h₄,h₂,h₁,h₀,h.top8,
      coeff_eq_zero_of_natDegree_lt (h.hdeg.trans_lt (by decide : 8 < 12))]
  have ht : retraction H T T = T := by
    obtain ⟨h₄,h₂,h₁,h₀⟩ := h.zero12
    simp [retraction_apply,h₄,h₂,h₁,h₀,h.floor,h.top12]
  obtain ⟨v,hv,b,rfl⟩ := mem_augment.mp hz
  obtain ⟨u,hu,a,rfl⟩ := mem_augment.mp hv
  rw [map_add,map_add,map_smul,map_smul,retraction_early H T hu,hh,ht]

theorem prefixRetraction_weak (hs : StandardPair F G) (hf : F ∈ P.V*P.V)
    (hg : G ∈ P.V*P.V) (hz : z ∈ P.V) : prefixRetraction F G z = z := by
  obtain ⟨H,T,h,he⟩ := P.reduced
  rw [he] at hf hg hz
  obtain ⟨h₁,h₂⟩ := h.recover hs hf hg
  rw [prefixRetraction,h₁,h₂,h.retraction_fixed hz]

end
end StructureCompetition.PencilSelection
