module

public import O5ReluExponentialPrefix

@[expose] public section

/-! Instantiation of the exact fixed residual fan in the exponential branch.
Only unresolved gate forms stay nonlinear. The rule is valid before any
assumption of convergence to a single original mask. -/
open Filter Finset
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionNonzeroLimit
open MAIS.SelectionFaceTaylor

namespace MAIS.O5Exponential
noncomputable section
variable {A : Type*} {I G : Type} [Group G] [Fintype G] [Fintype I]

abbrev GateStatus (I G : Type) := I → G → G → Option Bool

def residualMask (s : GateStatus I G) (v : Params I G) : GateMask I G :=
  fun i a b => (s i a b).getD (maskAt v i a b)

def hybridGate (s : GateStatus I G) (v : Params I G) (i : I) (a b : G) : ℝ :=
  match s i a b with
  | none => max 0 (gate v i a b)
  | some true => gate v i a b
  | some false => 0

def hybridLogits (s : GateStatus I G) (v : Params I G) (a b c : G) : ℝ :=
  ∑ i, hybridGate s v i a b * v.2.2 i c

omit [Group G] [Fintype G] in
theorem hybridLogits_freeze (s : GateStatus I G) (v : Params I G) :
    hybridLogits s v = frozenLogits (residualMask s v) v := by
  funext a b c
  unfold hybridLogits frozenLogits
  apply Finset.sum_congr rfl
  intro i hi
  have hg : gate v i a b = v.1 i a + v.2.1 i b := rfl
  rw [← hg]
  cases h : s i a b with
  | some j => cases j <;> simp [hybridGate, residualMask, h]
  | none =>
    by_cases hp : 0 ≤ gate v i a b
    · simp [hybridGate, residualMask, h, maskAt, hp]
    · simp [hybridGate, residualMask, h, maskAt, hp, max_eq_left (le_of_not_ge hp)]

omit [Group G] in
theorem continuous_hybridLogits (s : GateStatus I G) :
    Continuous (hybridLogits s : Params I G → Tensor G) := by
  refine continuous_pi (fun a => continuous_pi (fun b => continuous_pi (fun c => ?_)))
  unfold hybridLogits
  apply continuous_finsetSum
  intro i hi
  unfold hybridGate
  cases h : s i a b with
  | none => simp only []; unfold gate; fun_prop
  | some j =>
    cases j
    · simpa only [zero_mul] using (continuous_const : Continuous (fun _ : Params I G => (0:ℝ)))
    · unfold gate
      fun_prop

/-- A late original active mask is exactly the mask of one fixed hybrid
residual fan; all physical ties at late times come from unresolved gates. -/
theorem physical_residual_fan (S : Finset A) (r : A → ℝ) (c : A → Params I G)
    (y : ℝ → Params I G) (last : ℝ) (hr : ∀ i ∈ S, last ≤ r i)
    (hy : Tendsto (fun t => Real.exp (-last * t) • y t) atTop (𝓝 0)) :
    let P := modeSum S r c
    ∃ s : GateStatus I G,
      (∀ i a b t, s i a b = none → gate (P t) i a b = 0) ∧
      (∀ᶠ t in atTop, ClosedAt (fun i a b => (s i a b).getD true) (P t) ∧
        maskAt (P t + y t) = residualMask s (y t) ∧
        ∀ i a b, gate (P t + y t) i a b = 0 ↔
          s i a b = none ∧ gate (y t) i a b = 0) := by
  classical
  dsimp only
  let P := modeSum S r c
  have hc (k : I × G × G) : ∃ z : Option Bool,
    (∀ t, z = none → gate (P t) k.1 k.2.1 k.2.2 = 0) ∧
    ∀ᶠ t in atTop, match z with
      | none => gate (P t + y t) k.1 k.2.1 k.2.2 = gate (y t) k.1 k.2.1 k.2.2
      | some true => 0 < gate (P t) k.1 k.2.1 k.2.2 ∧ 0 < gate (P t + y t) k.1 k.2.1 k.2.2
      | some false => gate (P t) k.1 k.2.1 k.2.2 < 0 ∧ gate (P t + y t) k.1 k.2.1 k.2.2 < 0 := by
    rcases gate_prefix_dichotomy S r c y last hr hy k.1 k.2.1 k.2.2 with h | h | h
    · exact ⟨none, fun t _ => (h t).1, .of_forall (fun t => (h t).2)⟩
    · exact ⟨some true, by simp, h⟩
    · exact ⟨some false, by simp, h⟩
  choose st hs he using hc
  let s i a b := st (i,a,b)
  refine ⟨s,fun i a b t h => hs (i,a,b) t h,?_⟩
  filter_upwards [(Filter.eventually_all_finite Set.finite_univ).2 (fun k _ => he k)] with t ht
  have h₀ (i : I) (a b : G) := ht (i,a,b) (Set.mem_univ _)
  refine ⟨?_,?_,?_⟩
  · intro i a b
    have hh := h₀ i a b
    change (if (s i a b).getD true then 0 ≤ gate (P t) i a b else gate (P t) i a b ≤ 0)
    cases h : s i a b with
    | none => simp [hs (i,a,b) t h]
    | some j =>
      have hm : st (i,a,b) = some j := h
      cases j <;> simp only [hm] at hh <;> simp [hh.1.le]
  · funext i a b
    have hh := h₀ i a b
    change decide (0 ≤ gate (P t + y t) i a b) = (s i a b).getD (decide (0 ≤ gate (y t) i a b))
    cases h : s i a b with
    | none =>
      have hm : st (i,a,b) = none := h
      simp only [hm] at hh
      simp [hh]
    | some j =>
      have hm : st (i,a,b) = some j := h
      cases j
      · simp only [hm] at hh
        simp [not_le.mpr hh.2]
      · simp only [hm] at hh
        simp [hh.2.le]
  · intro i a b
    change gate (P t + y t) i a b = 0 ↔ s i a b = none ∧ gate (y t) i a b = 0
    have hh := h₀ i a b
    cases h : s i a b with
    | none =>
      have hm : st (i,a,b) = none := h
      simp only [hm] at hh
      simp [hh]
    | some j =>
      have hm : st (i,a,b) = some j := h
      cases j
      · simp only [hm] at hh
        simp [hh.2.ne]
      · simp only [hm] at hh
        simp [hh.2.ne']

/-- Physical centered tensor of the original retained modes: either zero
on a tail, or a nonzero first exponent after every cancellation. The
threshold relation between the finitely many rates and a residual is
not needed for this output statement. -/
theorem physical_prefix_output_dichotomy (S : Finset A) (r : A → ℝ) (c : A → Params I G) :
    (∀ᶠ t in atTop, centeredLogits (modeSum S r c t) = 0) ∨
      ∃ a ∈ ((S ×ˢ S).image (fun ij => r ij.1 + r ij.2)), ∃ w : Tensor G,
        w ≠ 0 ∧ Tendsto (fun t => Real.exp (-a * t) • centeredLogits (modeSum S r c t)) atTop (𝓝 w) := by
  classical
  obtain ⟨last, hl⟩ := (S.image r).finite_toSet.bddBelow
  have hr (i : A) (hi : i ∈ S) : last ≤ r i :=
    hl (Finset.mem_image_of_mem r hi)
  have hy : Tendsto (fun t : ℝ => Real.exp (-last * t) • (0 : Params I G)) atTop (𝓝 0) := by simp
  obtain ⟨s,_,he⟩ := physical_residual_fan S r c (fun _ => 0) last hr hy
  apply centered_actual_modeSum S r c (fun i a b => (s i a b).getD true)
  filter_upwards [he] with t ht
  exact ht.1

#print axioms physical_residual_fan
#print axioms physical_prefix_output_dichotomy
end
end MAIS.O5Exponential
