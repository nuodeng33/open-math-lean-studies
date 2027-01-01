import EllipticGateSphere

open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I F : Type} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℂ F]

def radius (m : ℕ) : ℝ := Real.sqrt (1 / (m : ℝ))

theorem radius_anti {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    radius n ≤ radius m :=
  Real.sqrt_le_sqrt (one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast h))

def rowSphere (I F : Type) [Fintype I] [NormedAddCommGroup F] : Set (Block I F) :=
  Metric.sphere 0 1

theorem equal_signal (u : F) (hu : ‖u‖ = 1) (S : Finset I) (hs : S.Nonempty) :
    ∃ x ∈ rowSphere I F, ∀ i ∈ S, strategyErr off i x = radius S.card := by
  classical
  let x : Block I F := WithLp.toLp 2
    (fun i => if i ∈ S then (radius S.card : ℂ) • u else 0)
  have hx (i : I) (hi : i ∈ S) : ‖x i‖ = radius S.card := by
    simp [x,hi,norm_smul,hu,radius,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨x,?_,fun i hi => (exact_off i x).trans (hx i hi)⟩
  rw [rowSphere,Metric.mem_sphere,dist_zero_right]
  have he : ‖x‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2,← Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by simp [x,hi])]
    have hp : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    rw [Finset.sum_congr rfl (fun i hi => congrArg (· ^ 2) (hx i hi)),
      Finset.sum_const, nsmul_eq_mul,radius, Real.sq_sqrt (by positivity)]
    field_simp
  nlinarith [norm_nonneg x]

end EllipticGate
