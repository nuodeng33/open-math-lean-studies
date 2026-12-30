import KSFinalWitness
import KSFinalDegree

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Triple

open Polynomial

variable [DecidableEq I] [Fintype I] [Nontrivial A]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I A) (J : Adjoint K A) (hJ : ∀ i, J.ρ (F.E i) = F.E i)
    (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y)=L (y*x)) (htr : ∀ x, L (J.ρ x) = L x)

def read : Module.End K (Block A) := (amplify F).response (trace L) * (adj J).mask

include hJ hL htr

omit [CharZero K] in
theorem all_levels (j : Fin (Fintype.card I+1)) :
    ∃ x : Block A, x ≠ 0 ∧ (adj J).mask x = x ∧
      read F J L x = signLevel K (Fintype.card I) j.val • x ∧
      (amplify F).proj (trace L) x = 0 := by
  have hle : j.val ≤ (Finset.univ : Finset I).card := by rw [Finset.card_univ];omega
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq hle
  let x := (adj J).mask (test F s)
  have hh : (adj J).mask x = x := (adj J).mask_fixed ((adj J).mask_image _)
  have hz : (amplify F).proj (trace L) x = 0 := masked_zero F J hJ L hL htr s
  refine ⟨x,test_visible F J s,hh,?_,hz⟩
  change (amplify F).response (trace L) ((adj J).mask x) = _
  rw [hh,Family.response_val,hz,smul_zero,zero_sub, sum_signs s _ x (masked_sign F J hJ s),
    smul_smul,← neg_smul,hs,signLevel]
  congr 1
  ring

/-- A matching upper and lower bound for recovering the projector by a
    polynomial of the *one* observed operator after self-adjoint projection. -/
theorem sharp_degree [Nonempty I] {m : ℕ} (hm : L 1 = m) (hm' : 4 < 3*m) :
    let P := (amplify F).proj (trace L)
    let good := fun p : Polynomial K => aeval (read F J L) p * (adj J).mask = P
    (∃ p, good p ∧ p.natDegree = Fintype.card I+1) ∧
      (∀ p, good p → Fintype.card I+1 ≤ p.natDegree) := by
  have h1 : trace L 1 = ((3*m:ℕ):K) := by rw [trace_one,hm]; push_cast; rfl
  have hne : trace L 1 ≠ 0 := by rw [h1];exact Nat.cast_ne_zero.mpr (by omega)
  let d := Fintype.card I
  let l := signSpectrum K d
  let c := filterValue (signal K d (3*m)) l
  have hc : c ≠ 0 := filter_ne _ _ (signal_separated _ _ hm')
  constructor
  · refine ⟨C c⁻¹ * filterPoly l,?_,?_⟩
    · change aeval (read F J L) _ * (adj J).mask = _
      rw [map_mul,aeval_C,run_as_polynomial,mul_assoc,read,
        (amplify F).read_axes (trace L) (trace_cyclic L hL) h1 hm' (adj J)
          (adj_fixed F J hJ) (adj_trace J L htr), ← Algebra.smul_def]
      exact inv_smul_smul₀ hc _
    · rw [natDegree_C_mul (inv_ne_zero hc),filter_degree]
      simp [l,signSpectrum,d]
  · intro p hp
    have hp0 : (amplify F).proj (trace L) ≠ 0 := by
      intro he
      obtain ⟨i⟩ := ‹Nonempty I›
      have hh := (amplify F).proj_letter (trace L) (trace_cyclic L hL) hne i
      rw [he,LinearMap.zero_apply] at hh
      exact ((amplify F).isUnit i).ne_zero hh.symm
    have hr := degree_lower (read F J L) (adj J).mask _ hp0 _
      (signLevel_injective (K := K) d) (all_levels F J hJ L hL htr) p hp
    rw [Fintype.card_fin] at hr
    exact hr

end Triple
end
end KSFinal
