module

public import O5WeightedAngularLimit

@[expose] public section

/-! Uniformization at one corrected-energy level. The slope is local,
but the exponent and constant are common on a compact set. Faces whose
unit spheres miss the limiting level are automatically removed. -/
open Filter Set
open scoped Topology
namespace MAIS.O5SlopeUniform
noncomputable section

private theorem uniform_finite_power_bounds {X W : Type*} {δ q : X → ℝ}
    {U : W → Set X} {a c : W → ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i < 1) (hc : ∀ i, 0 < c i)
    (hq : ∀ x, 0 ≤ q x)
    (hU : ∀ i x, x ∈ U i → δ x ^ (a i) ≤ c i*q x) (S : Finset W) :
    ∃ α C : ℝ, 1/2 ≤ α ∧ α < 1 ∧ 0 < C ∧
      ∀ i ∈ S, ∀ x ∈ U i, 0 ≤ δ x → δ x ≤ 1 → δ x^α ≤ C*q x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1/2,1,le_rfl,by norm_num,one_pos,by simp⟩
  | @insert i S his ih =>
    obtain ⟨A,C,hA,hA',hC,hS⟩ := ih
    let B := max A (a i)
    let K := max C (c i)
    refine ⟨B,K,hA.trans (le_max_left _ _),max_lt hA' (ha i).2,
      hC.trans_le (le_max_left _ _),?_⟩
    intro j hj x hx hn ho
    rw [Finset.mem_insert] at hj
    rcases hj with hi | hj
    · subst j
      exact (Real.rpow_le_rpow_of_exponent_ge' hn ho (ha i).1 (le_max_right _ _)).trans <|
        (hU i x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hq x))
    · have hAnon : 0 ≤ A := (by norm_num : (0:ℝ) ≤ 1/2).trans hA
      exact (Real.rpow_le_rpow_of_exponent_ge' hn ho hAnon (le_max_left _ _)).trans <|
        (hS j hj x hx hn ho).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hq x))

/-- A finite subcover of the exact level suffices. Compact points outside
that subcover stay separated from the level. No assumption that the level
is nonempty, or that its points are critical, is inserted. -/
theorem uniform_slope_near_compact_level {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f q : X → ℝ) (hf : Continuous f)
    (hq : ∀ x, 0 ≤ q x) (l : ℝ)
    (h : ∀ x ∈ K, f x = l → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ a c : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 < c ∧
        ∀ y ∈ U, y ∈ K → |f y-l|^a ≤ c*q y) :
    ∃ ε α C : ℝ, 0 < ε ∧ 1/2 ≤ α ∧ α < 1 ∧ 0 < C ∧
      ∀ x ∈ K, |f x-l| ≤ ε → |f x-l|^α ≤ C*q x := by
  classical
  let Z := K ∩ {x | f x = l}
  have hZ : IsCompact Z := hK.inter_right (isClosed_eq hf continuous_const)
  have hData (x : Z) := h x x.2.1 x.2.2
  choose U hoc hmem a c ha hA hc hU using hData
  obtain ⟨S,hCover⟩ := hZ.elim_finite_subcover U hoc
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩)
  let O := ⋃ i ∈ S, U i
  have hO : IsOpen O := isOpen_iUnion fun i => isOpen_iUnion fun _ => hoc i
  obtain ⟨α,C,hAlpha,hAlpha',hC,hSlope⟩ := uniform_finite_power_bounds
    (U := fun i => U i ∩ K) (fun i => ⟨ha i,hA i⟩) hc hq
    (fun i x hx => hU i x hx.1 hx.2) S
  let Gap := fun x => |f x-l|
  have hGap : Continuous Gap := (hf.sub continuous_const).abs
  have hSep : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ K, Gap x ≤ ε → x ∈ O := by
    by_cases hn : (K \ O).Nonempty
    · have hKO : IsCompact (K \ O) := hK.inter_right hO.isClosed_compl
      obtain ⟨z,hz,hmin⟩ := hKO.exists_isMinOn hn hGap.continuousOn
      have hz₀ : 0 < Gap z := by
        apply abs_pos.mpr
        intro hz0
        have hh : z ∈ Z := ⟨hz.1,sub_eq_zero.mp hz0⟩
        exact hz.2 (hCover hh)
      let ε := min 1 (Gap z/2)
      refine ⟨ε,lt_min one_pos (by linarith only [hz₀]),min_le_left _ _,?_⟩
      intro x hx hδ
      by_contra hxo
      have hM : Gap z ≤ Gap x := hmin ⟨hx,hxo⟩
      have hE : ε ≤ Gap z/2 := min_le_right _ _
      linarith only [hδ,hM,hE,hz₀]
    · exact ⟨1,one_pos,le_rfl,fun x hx _ => by
        by_contra hxo
        exact hn ⟨x,hx,hxo⟩⟩
  obtain ⟨ε,hε,hε₁,hεO⟩ := hSep
  refine ⟨ε,α,C,hε,hAlpha,hAlpha',hC,?_⟩
  intro x hx hd
  have hm := hεO x hx hd
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  obtain ⟨his,hiu⟩ := mem_iUnion.mp hi
  exact hSlope i his x ⟨hiu,hx⟩ (abs_nonneg _) (hd.trans hε₁)

#print axioms uniform_slope_near_compact_level
end
end MAIS.O5SlopeUniform
