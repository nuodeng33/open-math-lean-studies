import EllipticGateLower

open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I F : Type} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [NormedSpace ℂ F] in
theorem light (S : Finset I) (hs : S.Nonempty) {x : Block I F}
    (hx : x ∈ rowSphere I F) : ∃ i ∈ S, ‖x i‖ ≤ radius S.card := by
  rw [rowSphere,Metric.mem_sphere,dist_zero_right] at hx
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  by_contra! hc
  have h : (1 : ℝ) < 1 :=
    calc
      1 = ∑ _i ∈ S, (1 / (S.card : ℝ)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        field_simp
      _ < ∑ i ∈ S, ‖x i‖ ^ 2 := by
        apply Finset.sum_lt_sum_of_nonempty hs
        intro i hi
        have hl := hc i hi
        unfold radius at hl
        nlinarith [Real.sqrt_nonneg (1 / (S.card : ℝ)),
          Real.sq_sqrt (show 0 ≤ 1 / (S.card : ℝ) by positivity)]
      _ ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
      _ = 1 := by rw [← PiLp.norm_sq_eq_of_L2,hx,one_pow]
  exact (lt_irrefl _) h

variable [FiniteDimensional ℂ F] [Nonempty I]

omit [Nonempty I] in
theorem sphere_compact : IsCompact (rowSphere I F) :=
  isCompact_sphere _ _

omit [FiniteDimensional ℂ F] in
theorem sphere_ne (u : F) (hu : ‖u‖ = 1) : (rowSphere I F).Nonempty :=
  let h := equal_signal u hu (Finset.univ : Finset I) Finset.univ_nonempty
  ⟨h.choose,h.choose_spec.1⟩

end EllipticGate
