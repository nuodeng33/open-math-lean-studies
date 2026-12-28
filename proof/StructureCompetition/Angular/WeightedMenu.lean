module
public import StructureCompetition.Angular.WeightedProduct

/-! WEIGHTED-CUBE (P) for every finite nonempty binary menu. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set
open scoped ENNReal
noncomputable section

def cubeValues {s : ℕ} (T : Finset (Fin s → Bool)) (ht : T.Nonempty) : Set ℝ :=
  {x | ∃ (σ : Fin s → Bool) (w : Fin s → ℝ), (∀i,0≤w i) ∧ ∑i,w i=1 ∧
    x=T.inf' ht (disagreement w σ)}

theorem cubeValues_bdd {s : ℕ} (T : Finset (Fin s → Bool)) (ht : T.Nonempty) :
    BddAbove (cubeValues T ht) := by
  refine ⟨1,?_⟩
  rintro _ ⟨σ,w,hw,hs,rfl⟩
  obtain ⟨τ,hτ⟩ := ht
  apply (Finset.inf'_le (f:=disagreement w σ) hτ).trans
  rw [disagreement,←hs]
  apply Finset.sum_le_sum
  intro i _
  split <;> first | exact hw _ | exact le_rfl

variable {E : Type*} [TopologicalSpace E] {f : E → ℂ}
theorem BinaryOutputs.weighted_formula {s : ℕ} (hs : 0<s) (h : BinaryOutputs f)
    (p : ℝ≥0∞) [Fact (1≤p)] (hp : 0<p.toReal)
    {a : ℝ} (ha : 0<a)
    (sharp : ∀ b, Metric.infDist (h.privatePoint b) (outSet f (h.component (!b)))=a)
    (bound : ∀ b z, ‖z‖=1 → Metric.infDist z (outSet f (h.component b)) ≤ a)
    (T : Finset (Fin s → Bool)) (ht : T.Nonempty) :
    menuErr (h.wordBox p) (Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1) T ht =
      a * sSup (cubeValues T ht) ^ (1/p.toReal) := by
  classical
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  let S := fun τ : Fin s → Bool => h.wordBox p τ
  let K := Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1
  let m := menuErr S K T ht
  have hk : IsCompact K := isCompact_sphere ..
  have hn : K.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hm : 0≤m := menuErr_nonneg S hk hn _ ht
  obtain ⟨z,hz,hmz,_⟩ := exists_max_menuPointErr S hk hn T ht
  have hzn : ‖z‖=1 := by simpa [K] using hz
  let w (i : Fin s) := ‖z i‖^p.toReal
  have hw i : 0≤w i := Real.rpow_nonneg (norm_nonneg _) _
  have hsum : ∑i,w i=1 := by
    have e := congrArg (fun t : ℝ => t^p.toReal) hzn
    rw [PiLp.norm_eq_sum hp, ←Real.rpow_mul (Finset.sum_nonneg fun i _ => hw i),
      one_div_mul_cancel hp.ne',Real.rpow_one,Real.one_rpow] at e
    exact e
  obtain ⟨σ,hu⟩ := h.weight_upper p hp ha.le bound z
  have hv : T.inf' ht (disagreement w σ) ∈ cubeValues T ht := ⟨σ,w,hw,hsum,rfl⟩
  have ap : 0 < a^p.toReal := Real.rpow_pos_of_pos ha _
  have key : sSup (cubeValues T ht) = m^p.toReal / a^p.toReal := by
    apply le_antisymm
    · apply csSup_le ⟨_,hv⟩
      rintro _ ⟨v,u,hnn,hus,rfl⟩
      obtain ⟨y,hy,he⟩ := h.weight_realized p hp ha.le sharp v u hnn hus
      obtain ⟨b,hb,hb'⟩ := Finset.exists_mem_eq_inf' ht (fun τ => strategyErr S τ y)
      have hyK : y∈K := by simpa [K] using hy
      have hle := Real.rpow_le_rpow (menuPointErr_nonneg S T ht y)
        (menuPointErr_le_menuErr S hk T ht hyK) hp.le
      change (T.inf' ht (fun τ => strategyErr S τ y))^p.toReal ≤ m^p.toReal at hle
      rw [hb',strategyErr_eq_infDist_S,show S b=h.wordBox p b from rfl,he] at hle
      rw [le_div_iff₀ ap,mul_comm]
      exact (mul_le_mul_of_nonneg_left (Finset.inf'_le (f:=disagreement u v) hb) ap.le).trans hle
    · rw [div_le_iff₀ ap,mul_comm]
      obtain ⟨b,hb,hb'⟩ := Finset.exists_mem_eq_inf' ht (disagreement w σ)
      have hmin : m≤Metric.infDist z (h.wordBox p b) := by
        rw [show m=menuPointErr S T ht z from hmz.symm,←strategyErr_eq_infDist_S S b z]
        exact Finset.inf'_le (f:=fun τ => strategyErr S τ z) hb
      have hle := (Real.rpow_le_rpow hm hmin hp.le).trans (hu b)
      have hv' := le_csSup (cubeValues_bdd T ht) hv
      rw [hb'] at hv'
      exact hle.trans (mul_le_mul_of_nonneg_left hv' ap.le)
  change m = _
  rw [key,←Real.div_rpow hm ha.le,←Real.rpow_mul (div_nonneg hm ha.le),
    mul_one_div_cancel hp.ne',Real.rpow_one]
  field_simp

/-- The original sextic meets the universal formula (P), with actual stable cones
and Euclidean planar factor. This existential uses the same two long outputs
simultaneously for every block count, every finite exponent, and every menu. -/
theorem sextic_weighted_formula {η : ℝ} (he : 0<η) :
    ∃ h : BinaryOutputs (sextic η), ∀ {s : ℕ}, 0<s → ∀ (p : ℝ≥0∞) [Fact (1≤p)],
      0<p.toReal → ∀ (T : Finset (Fin s → Bool)) (ht : T.Nonempty),
      menuErr (h.wordBox p) (Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1) T ht =
        sexticError η * sSup (cubeValues T ht) ^ (1/p.toReal) := by
  obtain ⟨h,hsh,hb⟩ := sextic_binary_sharp he
  refine ⟨h, ?_⟩
  intro s hs p inst hp T ht
  have ha : 0<sexticError η := by unfold sexticError;positivity
  exact h.weighted_formula hs p hp ha hsh hb T ht

#print axioms sextic_weighted_formula
#print axioms BinaryOutputs.weighted_formula
end
end StructureCompetition.Angular
