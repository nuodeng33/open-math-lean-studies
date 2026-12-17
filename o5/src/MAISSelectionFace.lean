module

public import MAISSelectionRadial
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# ReLU gate faces and tangential derivatives

A tangent perturbation leaves all tied gates at zero. Every closed mask
then represents the same objective on a neighborhood in the tangent line.
-/

open Filter Set
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial

namespace MAIS.SelectionFace

noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

def gate (p : Params I G) (i : I) (a c : G) : ℝ := p.1 i a + p.2.1 i c

def Tangent (p v : Params I G) : Prop := ∀ i a c, gate p i a c = 0 → gate v i a c = 0

omit [Fintype I] [Fintype G] [Group G] in
theorem gate_add_smul (p v : Params I G) (t : ℝ) (i : I) (a c : G) :
    gate (p + t • v) i a c = gate p i a c + t * gate v i a c := by
  simp [gate, smul_eq_mul]
  ring

omit [Group G] in
theorem eventually_closedAt_tangent (b : GateMask I G) (p v : Params I G)
    (hb : ClosedAt b p) (hv : Tangent p v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ClosedAt b (p + t • v) := by
  classical
  have hs (k : I × G × G) : ∀ᶠ t in 𝓝 (0 : ℝ),
      if b k.1 k.2.1 k.2.2 then 0 ≤ gate p k.1 k.2.1 k.2.2 + t * gate v k.1 k.2.1 k.2.2
      else gate p k.1 k.2.1 k.2.2 + t * gate v k.1 k.2.1 k.2.2 ≤ 0 := by
    rcases k with ⟨i, a, c⟩
    have h0 : if b i a c then 0 ≤ gate p i a c else gate p i a c ≤ 0 := hb i a c
    by_cases heq : gate p i a c = 0
    · simp [heq, hv i a c heq]
    · have hc : Continuous (fun t : ℝ => gate p i a c + t * gate v i a c) := by fun_prop
      have ht : Tendsto (fun t : ℝ => gate p i a c + t * gate v i a c) (𝓝 0)
          (𝓝 (gate p i a c)) := by simpa using hc.tendsto (0 : ℝ)
      cases hm : b i a c
      · have hp : gate p i a c < 0 := lt_of_le_of_ne (by simpa [hm] using h0) heq
        simpa [hm] using (ht.eventually_lt_const hp).mono (fun _ h => h.le)
      · have hp : 0 < gate p i a c := lt_of_le_of_ne (by simpa [hm] using h0) (Ne.symm heq)
        simpa [hm] using (ht.eventually_const_lt hp).mono (fun _ h => h.le)
  have hh := (Filter.eventually_all_finite (Set.finite_univ (α := I × G × G))).2
      (fun k _ => hs k)
  filter_upwards [hh] with t ht i a c
  change if b i a c then 0 ≤ gate (p + t • v) i a c else gate (p + t • v) i a c ≤ 0
  rw [gate_add_smul]
  exact ht (i,a,c) (Set.mem_univ _)

theorem eventually_frozen_eq_objective (rate : ℝ) (b : GateMask I G) (p v : Params I G)
    (hb : ClosedAt b p) (hv : Tangent p v) :
    (fun t : ℝ => objective rate (p + t • v)) =ᶠ[𝓝 0]
    (fun t : ℝ => frozenObjective rate b (p + t • v)) := by
  filter_upwards [eventually_closedAt_tangent b p v hb hv] with t ht
  unfold objective decayObjective networkCrossEntropy frozenObjective normSq
  rw [frozen_eq_raw b _ ht]
  rfl

/-- Every compatible frozen derivative gives the same actual tangent-line derivative. -/
theorem hasDerivAt_objective_tangent (rate : ℝ) (b : GateMask I G) (p v : Params I G)
    (hb : ClosedAt b p) (hv : Tangent p v) {L : Params I G →L[ℝ] ℝ}
    (hL : HasFDerivAt (frozenObjective rate b) L p) :
    HasDerivAt (fun t : ℝ => objective rate (p + t • v)) (L v) 0 := by
  have hLine : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    apply (hasDerivAt_const_add_iff p).2
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hAt : HasFDerivAt (frozenObjective rate b) L (p + (0 : ℝ) • v) := by simpa using hL
  have h := hAt.comp_hasDerivAt (0 : ℝ) hLine
  exact h.congr_of_eventuallyEq (eventually_frozen_eq_objective rate b p v hb hv)

theorem fderiv_agrees_on_tangent (rate : ℝ) (b₁ b₂ : GateMask I G) (p v : Params I G)
    (hb₁ : ClosedAt b₁ p) (hb₂ : ClosedAt b₂ p) (hv : Tangent p v)
    {L₁ L₂ : Params I G →L[ℝ] ℝ}
    (h₁ : HasFDerivAt (frozenObjective rate b₁) L₁ p)
    (h₂ : HasFDerivAt (frozenObjective rate b₂) L₂ p) : L₁ v = L₂ v :=
  (hasDerivAt_objective_tangent rate b₁ p v hb₁ hv h₁).unique
    (hasDerivAt_objective_tangent rate b₂ p v hb₂ hv h₂)

theorem smooth_frozenObjective (rate : ℝ) (b : GateMask I G) :
    ContDiff ℝ 1 (frozenObjective rate b) := by
  have hLogit (a c d : G) : ContDiff ℝ 1 (fun p : Params I G => frozenLogits b p a c d) := by
    unfold frozenLogits
    apply ContDiff.sum
    intro i _
    cases h : b i a c <;> simp only [h, Bool.false_eq_true, if_false, if_true, zero_mul] <;>
      fun_prop
  have hCE (a c : G) : ContDiff ℝ 1 (fun p : Params I G =>
      crossEntropy (frozenLogits b p a c) (a * c)) := by
    unfold crossEntropy
    apply ContDiff.sub _ (hLogit a c (a*c))
    apply ContDiff.log
    · fun_prop
    · intro p
      exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  unfold frozenObjective tableMean normSq networkSqNorm parameterSqNorm sqNorm
  fun_prop

/-- The mask obtained by using the active formula exactly when the gate is nonnegative. -/
def maskAt (p : Params I G) : GateMask I G := fun i a c => decide (0 ≤ gate p i a c)

omit [Group G] [Fintype G] [Fintype I] in
theorem closedAt_maskAt (p : Params I G) : ClosedAt (maskAt p) p := by
  intro i a c
  change (if decide (0 ≤ gate p i a c) then 0 ≤ gate p i a c else gate p i a c ≤ 0)
  by_cases hp : 0 ≤ gate p i a c
  · simp [hp]
  · simpa [hp] using (lt_of_not_ge hp).le

omit [Group G] [Fintype G] [Fintype I] in
private theorem gate_continuous (i : I) (a c : G) : Continuous (fun p : Params I G => gate p i a c) := by
  unfold gate
  fun_prop

omit [Group G] in
private theorem eventually_tangent_of_tendsto {T : Type*} {f : Filter T}
    {p v : Params I G} {x : T → Params I G} (hx : Tendsto x f (𝓝 p)) (hv : Tangent p v) :
    ∀ᶠ n in f, Tangent (x n) v := by
  classical
  have hi (k : I × G × G) : ∀ᶠ n in f,
      gate (x n) k.1 k.2.1 k.2.2 = 0 → gate v k.1 k.2.1 k.2.2 = 0 := by
    rcases k with ⟨i, a, c⟩
    by_cases h : gate v i a c = 0
    · simp [h]
    · have hp : gate p i a c ≠ 0 := fun he => h (hv i a c he)
      have hOpen : IsOpen {y : ℝ | y ≠ 0} := isClosed_singleton.isOpen_compl
      have he := ((gate_continuous (I := I) i a c).tendsto p).comp hx
      filter_upwards [he.eventually (hOpen.mem_nhds hp)] with n hn hn0
      exact (hn hn0).elim
  have ht := (Filter.eventually_all_finite (Set.finite_univ (α := I × G × G))).2
    (fun k _ => hi k)
  filter_upwards [ht] with n hn i a c
  exact hn (i,a,c) (Set.mem_univ _)

omit [Group G] in
private theorem exists_frequent_mask (x : ℕ → Params I G) :
    ∃ b : GateMask I G, ∃ᶠ n in atTop, maskAt (x n) = b := by
  classical
  by_contra! h
  have he : ∀ b : GateMask I G, ∀ᶠ n in atTop, maskAt (x n) ≠ b := by
    simpa [Filter.Frequently] using h
  have hn := (Filter.eventually_all_finite (Set.finite_univ (α := GateMask I G))).2
    (fun b _ => he b)
  obtain ⟨_, hf⟩ := (hn.mono (fun n h' => h' (maskAt (x n)) (Set.mem_univ _) rfl)).exists
  exact hf

/-- Reachable derivatives agree with every closed mask on the tangent stratum. -/
theorem reachable_apply_tangent (rate : ℝ) (b : GateMask I G) (p v : Params I G)
    (hb : ClosedAt b p) (hv : Tangent p v) {L : Params I G →L[ℝ] ℝ}
    (hL : L ∈ reachable rate p) : L v = fderiv ℝ (frozenObjective rate b) p v := by
  obtain ⟨x, D, hx, hD, hdiff⟩ := hL
  obtain ⟨c, hc⟩ := exists_frequent_mask x
  let U : Set ℕ := {n | maskAt (x n) = c}
  let l : Filter ℕ := atTop ⊓ 𝓟 U
  haveI : NeBot l := frequently_mem_iff_neBot.mp hc
  have hx' := hx.mono_left (inf_le_left : l ≤ atTop)
  have hD' := hD.mono_left (inf_le_left : l ≤ atTop)
  have hch : ∀ᶠ n in l, ClosedAt c (x n) := by
    refine (eventually_inf_principal.mpr ?_ : ∀ᶠ n in l, ClosedAt c (x n))
    exact Eventually.of_forall (fun n hn => hn ▸ closedAt_maskAt (x n))
  have hcp : ClosedAt c p := by
    intro i a b'
    have hg := ((gate_continuous (I := I) i a b').tendsto p).comp hx'
    change if c i a b' then 0 ≤ gate p i a b' else gate p i a b' ≤ 0
    cases hh : c i a b'
    · simp only [Bool.false_eq_true, if_false]
      exact le_of_tendsto hg (hch.mono (fun n hn => by simpa [ClosedAt, hh, gate] using hn i a b'))
    · simp only [if_true]
      exact ge_of_tendsto hg (hch.mono (fun n hn => by simpa [ClosedAt, hh, gate] using hn i a b'))
  have htv := eventually_tangent_of_tendsto hx' hv
  have hSmooth := smooth_frozenObjective rate c
  have hSmooth' := smooth_frozenObjective rate b
  have hEventually : (fun n => fderiv ℝ (frozenObjective rate c) (x n) v) =ᶠ[l]
      (fun n => D n v) := by
    filter_upwards [hch, htv] with n hcn hvn
    have h₁ := hasDerivAt_objective_tangent rate c (x n) v hcn hvn
      ((hSmooth.differentiable (by simp) (x n)).hasFDerivAt)
    have hp : HasDerivAt (fun t : ℝ => x n + t • v) v 0 := by
      apply (hasDerivAt_const_add_iff (x n)).2
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hDₙ : HasFDerivAt (objective rate) (D n) (x n + (0 : ℝ) • v) := by simpa using hdiff n
    have h₂ := hDₙ.comp_hasDerivAt (0 : ℝ) hp
    exact h₁.unique h₂
  have hEval : Continuous fun (M : Params I G →L[ℝ] ℝ) => M v :=
    continuous_id.clm_apply continuous_const
  have hLeft := (hEval.tendsto L).comp hD'
  have hEvalSmooth : Continuous fun q => fderiv ℝ (frozenObjective rate c) q v :=
    (hSmooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hRight := (hEvalSmooth.tendsto p).comp hx'
  have hEq := tendsto_nhds_unique (hLeft.congr' hEventually.symm) hRight
  exact hEq.trans (fderiv_agrees_on_tangent rate c b p v hcp hb hv
    ((hSmooth.differentiable (by simp) p).hasFDerivAt)
    ((hSmooth'.differentiable (by simp) p).hasFDerivAt))

/-- Every Clarke subgradient of the original objective has the actual tangent pairing. -/
theorem clarke_apply_tangent (rate : ℝ) (b : GateMask I G) (p v : Params I G)
    (hb : ClosedAt b p) (hv : Tangent p v) {L : Params I G →L[ℝ] ℝ}
    (hL : L ∈ clarke rate p) : L v = fderiv ℝ (frozenObjective rate b) p v := by
  let S : Set (Params I G →L[ℝ] ℝ) := {M | M v = fderiv ℝ (frozenObjective rate b) p v}
  have hsub : reachable rate p ⊆ S := fun _ hm => reachable_apply_tangent rate b p v hb hv hm
  have hconv : Convex ℝ S := by
    intro M hM N hN a c _ha _hc hs
    change M v = _ at hM
    change N v = _ at hN
    change (a • M + c • N) v = _
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hM, hN]
    rw [← add_mul, hs, one_mul]
  have hclosed : IsClosed S :=
    isClosed_eq (continuous_id.clm_apply continuous_const) continuous_const
  exact closure_minimal (convexHull_min hsub hconv) hclosed hL

#print axioms smooth_frozenObjective
#print axioms clarke_apply_tangent
#print axioms eventually_closedAt_tangent
#print axioms hasDerivAt_objective_tangent
#print axioms fderiv_agrees_on_tangent

end
end MAIS.SelectionFace
