import PhysicalJetKernel

/-! The moving secant is stationary to first order in all 39 true outputs.
This derives the null column over the reals before any finite tests. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 Set Filter Topology
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 7600

theorem fixed_ends {a b V : ℝ} (hv : V ≠ 0) {F G B : ℝ → ℝ}
    (db : HasDerivAt B (b-a) 0)
    (left : ∀ t, G t + t * (F t-G t) = B t)
    (right : ∀ t, G t + V * (F t-G t) = B V)
    (f0 : F 0 = b) (g0 : G 0 = a) :
    HasDerivAt F 0 0 ∧ HasDerivAt G 0 0 := by
  obtain ⟨dG,dFG⟩ := secant_jet (f := G) (g := fun t => F t - G t) hv db left right
  simp only [f0,g0,sub_self,smul_zero] at dG dFG
  refine ⟨?_,dG⟩
  have he : F = (fun t => F t - G t) + G := by
    funext t
    simp only [Pi.add_apply,sub_add_cancel]
  have d := dFG.add dG
  rw [←he,zero_add] at d
  exact d

theorem stationary_packed {y V : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hv : V ≠ 0) (hV : listed y V) {i : ℕ} (hi : i < 48) :
    HasDerivAt (fun t => Radial.hi (chart y t V) i) 0 0 ∧
    HasDerivAt (fun t => Radial.lo (chart y t V) i) 0 0 := by
  rcases le_or_gt (Radial.degreeAt i) 24 with hd|hd
  · have f0 := packed_nonzero hy hp (Or.inl rfl) hV hv.symm hi hd
    apply fixed_ends hv (mark_jet hy hp hi hd) _ _ f0.1 f0.2
    · intro t
      have e : root (chart y t V) t := (markChart_positions ..).mpr (Or.inl rfl)
      have h := Radial.arm_row e i
      have a : (chart y t V).1 8 = -1 := rfl
      rw [mark_left,a,neg_one_mul,← sub_eq_add_neg] at h
      exact h.symm
    intro t
    have e : root (chart y t V) V := (markChart_positions ..).mpr (Or.inr rfl)
    have h := Radial.arm_row e i
    have a : (chart y t V).1 8 = -1 := rfl
    rw [mark_right,a,neg_one_mul,← sub_eq_add_neg] at h
    exact h.symm
  have ab (t : ℝ) := packed_absent (chart y t V) y hi hd
  exact ⟨(hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall fun t => (ab t).1),
    (hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall fun t => (ab t).2)⟩

theorem stationary_target (u : Eleven) {F G : ℝ → ℕ → ℝ} {j : ℕ}
    (d : ∀ i ≤ j, HasDerivAt (fun t => F t i) 0 0 ∧ HasDerivAt (fun t => G t i) 0 0) :
    HasDerivAt (fun t => Radial.target u (F t) (G t) j) 0 0 := by
  have tr {A : ℝ → ℕ → ℝ} (i b : ℕ) (h : HasDerivAt (fun t => A t i) 0 0) :
      HasDerivAt (fun t => Radial.trim b (A t) i) 0 0 := by
    by_cases e : Radial.degreeAt i ≤ b
    · simpa only [Radial.trim,ite_eq_left e] using h
    simp only [Radial.trim,ite_eq_right e]
    exact hasDerivAt_const _ _
  let T := fun i t => Radial.trim 24 (F t) i * Radial.trim 20 (G t) (j-i)
  have term (i : ℕ) (hi : i ∈ Finset.range (j+1)) : HasDerivAt (T i) 0 0 := by
    have le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h₁ := tr (A:=F) i 24 (d i le).1
    have h₂ := tr (A:=G) (j-i) 20 (d _ (Nat.sub_le _ _)).2
    simpa only [zero_mul,mul_zero,zero_add] using! h₁.mul h₂
  have hs := HasDerivAt.fun_sum (A:=T) (A':=fun _ => 0) term
  rw [Finset.sum_const_zero] at hs
  exact hs.add_const _

theorem actualKernel_model {y V : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hv : V ≠ 0) (hV : listed y V) :
    fderiv ℝ (model 0) (chart y 0 V) (actualKernel y V) = 0 := by
  have d := (MF25.Crossing44.Reconstructed.fixed_model_analytic (chart y 0 V)).differentiableAt
  apply (d.hasFDerivAt.comp_hasDerivAt 0 (actualKernel_derivative y hv)).unique
  rw [hasDerivAt_pi]
  intro a
  obtain ⟨l,b,n⟩ := slot_bounds a
  have le : Radial.address (slot a) < 48 := by unfold Radial.address; omega
  have he := stationary_target (frame y) (F:=fun t => Radial.hi (chart y t V))
    (G:=fun t => Radial.lo (chart y t V)) (j:=Radial.address (slot a))
    (fun i h => stationary_packed hy hp hv hV (h.trans_lt le))
  simp only [Function.comp_apply,Radial.packed_model,Radial.target_eq]
  exact he

#print axioms fixed_ends
#print axioms stationary_packed
#print axioms stationary_target
#print axioms actualKernel_model
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
