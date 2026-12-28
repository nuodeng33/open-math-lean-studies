import OrbitOpenJet

/-! An invertible coefficient first variation covers a neighborhood in all coordinates. -/
namespace MF25.FullOrbit.Jet
open Polynomial StructureCompetition.PrefixFamilies Filter Topology Module
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1200000
variable {r : ℕ} {f df : VectorAt r → ℝ[X]} {U : Set (VectorAt r)}

theorem cover (hf : Jet f df)
    (hker : ∀ v, vector r (df v)=0 → v=0) (hU : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (vector r (f 0)), ∃ x ∈ U, vector r (f x)=y := by
  let g : VectorAt r → VectorAt r := fun x => vector r (f x)
  have ha : AnalyticAt ℝ g 0 := analyticAt_pi_iff.mpr fun i => hf.smooth i.val
  let L := fderiv ℝ g 0
  have Lval (v : VectorAt r) : L v = vector r (df v) := by
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have h : HasFDerivAt g L ((0:ℝ) • v) := by
      rw [zero_smul]
      exact ha.differentiableAt.hasFDerivAt
    have eq : HasDerivAt (fun t : ℝ => g (t • v)) (L v) 0 :=
      h.comp_hasDerivAt (f := fun t : ℝ => t • v) 0 hv
    exact eq.unique (hasDerivAt_pi.mpr fun i => hf.slope v i.val)
  have inj : Function.Injective L.toLinearMap := by
    intro x y e
    change L x=L y at e
    exact sub_eq_zero.mp (hker _ (by rw [← Lval,map_sub,e,sub_self]))
  have onto : Function.Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (rfl : finrank ℝ (VectorAt r) = finrank ℝ (VectorAt r))).mp inj
  have eq : Filter.map g (𝓝 0) = 𝓝 (g 0) :=
    ha.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr onto)
  change g '' U ∈ 𝓝 (g 0)
  rw [← eq]
  exact image_mem_map hU

theorem above {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g dg : E → ℝ[X]}
    (h : Jet g dg) (hd : ∀ x, (g x).natDegree ≤ r) (v : E) {k : ℕ} (hk : r < k) :
    (dg v).coeff k = 0 := by
  have eq : (fun t : ℝ => (g (t • v)).coeff k) = fun _ => (0:ℝ) :=
    funext fun _ => coeff_eq_zero_of_natDegree_lt ((hd _).trans_lt hk)
  have hz := h.slope v k
  rw [eq] at hz
  exact hz.unique (hasDerivAt_const _ _)

theorem eval_cover (hf : Jet f df) (hd : ∀ x, (f x).natDegree ≤ r)
    (hker : ∀ v, (∀ i : Fin (r+1), (df v).eval (i.val : ℝ)=0) → v=0)
    (hU : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (vector r (f 0)), ∃ x ∈ U, vector r (f x)=y := by
  apply hf.cover _ hU
  intro v hv
  have zero : df v = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k ≤ r
    · exact congrFun hv ⟨k,Nat.lt_succ_of_le hk⟩
    · exact hf.above hd v (not_le.mp hk)
  exact hker v fun i => by rw [zero,eval_zero]

#print axioms cover
#print axioms eval_cover
end
end MF25.FullOrbit.Jet
