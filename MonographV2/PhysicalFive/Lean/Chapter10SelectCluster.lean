import Chapter10SelectMarks
import OrdinaryRootDecode

/-! The central guards persist when the three errors are prescribed. -/

namespace StructureCompetition.Physical45.CompensationRoots.Selection
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

open Set Filter Topology BoxCheck.Four

theorem roots_positions (z : Roots) (r : AtRoot z) : Positions z.x0 (finitePos z) := by
  refine ⟨finite_test z r, ?_, finite_pos_distinct z⟩
  intro i
  fin_cases i
  · exact inv_ne_zero (root_nonzero0 z)
  · exact inv_ne_zero (root_nonzero1 z)
  · exact inv_ne_zero (root_nonzero2 z)

theorem roots_complete (z : Roots) (r : AtRoot z) (v : ℝ) :
    finiteTest z.x0 v⁻¹ = 0 ↔ ∃ i, v = finitePos z i := by
  constructor
  · intro h
    obtain h₁ | h₂ | h₃ := (r.finite _).mp h
    · exact ⟨0, (inv_inv v).symm.trans (congrArg Inv.inv h₁)⟩
    · exact ⟨1, (inv_inv v).symm.trans (congrArg Inv.inv h₂)⟩
    · exact ⟨2, (inv_inv v).symm.trans (congrArg Inv.inv h₃)⟩
  · rintro ⟨i,rfl⟩
    exact finite_test z r i

def Good (θ : Triple) : Prop :=
  0 < θ 0 ∧ θ 1 < 0 ∧ 0 < θ 2 ∧ 0 < 1 + (77/9)*θ 1

theorem good_near {y : ℝ} (hy : y ∈ Ioo lo hi) (w : Triple) :
    ∀ᶠ d in 𝓝 (0:Triple), Good (assign y w d).param := by
  let f := fun d => (assign y w d).param
  have hc (i : Fin 3) : Continuous (fun d => f d i) :=
    (continuous_apply i).comp (assign_continuous y w)
  have hd : Continuous (fun d => 1 + (77/9)*f d 1) :=
    continuous_const.add (continuous_const.mul (hc 1))
  have h : Good (f 0) := by
    unfold f
    rw [assign_zero]
    exact upper_solution_guards hy
  exact ((hc 0).continuousAt.eventually (lt_mem_nhds h.1)).and
    (((hc 1).continuousAt.eventually (gt_mem_nhds h.2.1)).and
      (((hc 2).continuousAt.eventually (lt_mem_nhds h.2.2.1)).and
        (hd.continuousAt.eventually (lt_mem_nhds h.2.2.2))))

def mask (I : Finset (Fin 3)) (t : ℝ) : Triple := fun i => if i ∈ I then 0 else t

theorem mask_iff (I : Finset (Fin 3)) {t : ℝ} (ht : t ≠ 0) (i : Fin 3) :
    mask I t i = 0 ↔ i ∈ I := by
  by_cases h : i ∈ I <;> simp [mask, h, ht]

theorem mask_continuous (I : Finset (Fin 3)) : Continuous (mask I) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ I <;> simp only [mask, h, ↓reduceIte] <;> fun_prop

/-- Arbitrarily small nonzero errors off I, exact zero on I. Both the error
vector and the physical parameters may be restricted to prescribed open sets. -/
theorem choose_cluster (z : Roots) (r : AtRoot z) (I : Finset (Fin 3))
    {U V : Set Triple} (hU : U ∈ 𝓝 (center z.x0).param) (hV : V ∈ 𝓝 (0:Triple)) :
    ∃ t : ℝ, 0 < t ∧ mask I t ∈ V ∧
    let p := assign z.x0 (finitePos z) (mask I t)
    p.param ∈ U ∧ Good p.param ∧ errors z.x0 (finitePos z) p.param = mask I t ∧
    (∀ i, ∀ a,
      reciprocalRows (finitePos z i) (z.x0-tangentSlope z.x0*finitePos z i) a = (0,0) →
      ((∀ j, p.row (finitePos z i) (z.x0-tangentSlope z.x0*finitePos z i) a j =
        p.offset z.x0 j + finitePos z i*p.tilt z.x0 j) ↔ i ∈ I)) := by
  let y := z.x0
  let w := finitePos z
  have hA : ∀ᶠ d in 𝓝 (0:Triple), (assign y w d).param ∈ U :=
    (assign_continuous y w).continuousAt.preimage_mem_nhds (by rw [assign_zero]; exact hU)
  have hB : ∀ᶠ d in 𝓝 (0:Triple), d ∈ V := hV
  have hm : Tendsto (mask I) (𝓝 0) (𝓝 0) := by
    have h0 : mask I 0 = 0 := by funext i; simp [mask]
    simpa only [h0] using ((mask_continuous I).continuousAt (x:=0)).tendsto
  have h := hm.eventually (hB.and (hA.and (good_near r.hy w)))
  have h' := h.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hv,hu,hg⟩ := (pos.and h').exists
  have hw := roots_positions z r
  refine ⟨t,ht,hv,hu,hg,errors_assign r.hy r.hp hw _,?_⟩
  intro i a ha
  exact (finite_mark r.hy r.hp hw _ i a ha).trans (mask_iff I ht.ne' i)

#print axioms roots_complete
#print axioms choose_cluster
end
end StructureCompetition.Physical45.CompensationRoots.Selection
