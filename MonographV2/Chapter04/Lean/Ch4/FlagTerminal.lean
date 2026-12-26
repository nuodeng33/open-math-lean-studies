import Ch4.FlagSpaces
import Ch4.BranchCurve
import Ch4.DropPlanes

/-! The terminal projector uses the same parameters as every preceding
prefix. Its limit adds the line through P to the six-degree cap. -/
namespace MultiplicationBudget.DropUnion.LowFlags
open Polynomial Set Filter Topology
noncomputable section

def finalSpace (s : Rank32.Shape) (p : Fin 35 → ℝ) :=
  Submodule.span ℝ (range (wireBasis35 s p))

def appendLast (F : Fin 7 → E32) (P : E32) : Fin 8 → E32 := Fin.snoc F P

theorem append_tendsto {F : ℝ → Fin 7 → E32} {F₀ : Fin 7 → E32}
    {P : ℝ → E32} {P₀ : E32}
    (hF : Tendsto F (𝓝[≠] (0:ℝ)) (𝓝 F₀)) (hP : Tendsto P (𝓝[≠] (0:ℝ)) (𝓝 P₀)) :
    Tendsto (fun t => appendLast (F t) (P t)) (𝓝[≠] (0:ℝ)) (𝓝 (appendLast F₀ P₀)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [appendLast, Fin.snoc_last] using hP
  | cast j => simpa [appendLast] using tendsto_pi_nhds.mp hF j

theorem append_independent {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 31) :
    LinearIndependent ℝ (appendLast (standard 7) (polyToE32 P)) := by
  apply (monomial_independent (show 7 ≤ 7 from le_rfl)).finSnoc
  intro hm
  have h0 := (monomials_iff _).mp hm (⟨31,by decide⟩ : Fin 33) (by decide)
  have h1 : P.coeff 31 = 1 := by rw [←hd];exact hP
  exact zero_ne_one ((show P.coeff 31 = 0 from h0).symm.trans h1)

theorem append_span (P : E32) :
    Submodule.span ℝ (range (appendLast (standard 7) P)) = DegreeDrop.plane P := by
  have h : monomials 7 = DegreeDrop.low :=
    Submodule.ext (fun x => monomials_iff x)
  rw [appendLast,Fin.range_snoc,Submodule.span_insert,←monomials,h,sup_comm,DegreeDrop.plane]

theorem rows_in_final (s : Rank32.Shape) (p : Fin 35 → ℝ) :
    rowsSpace s p (n:=7) le_rfl ≤ finalSpace s p := by
  rw [rowsSpace,prefixSpace,Submodule.map_span,←range_comp]
  exact Submodule.span_mono (by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨i.val,by omega⟩,rfl⟩)

theorem rescaled_output {s : Rank32.Shape} {p : Fin 35 → ℝ} {t : ℝ} (ht : t ≠ 0)
    {P : ℝ[X]} (h : Rank32.wire s (fun j => C (p j)) X = target P t) :
    polyToE32 (P + C t * X^32) ∈ finalSpace s (dilateWireParams s t⁻¹ p) := by
  let p' := dilateWireParams s t⁻¹ p
  have hs : finalSpace s p' =
      Submodule.map polyToE32 (Submodule.span ℝ (range (wirePolyBasis35 s p'))) := by
    rw [Submodule.map_span,←range_comp]
    rfl
  rw [hs,←rescaled_target P ht]
  apply Submodule.mem_map_of_mem
  apply Submodule.smul_mem
  rw [←h]
  exact comp_C_mul_X_mem_dilated_span s ht (wire_mem_span_wirePolyBasis35 s p)

def lastBasis (U : Fin 7 → ℝ[X]) (P : ℝ[X]) (t : ℝ) :=
  appendLast (rescaled t U) (polyToE32 (P + C t * X^32))

theorem last_basis_span {s : Rank32.Shape} {p : Fin 35 → ℝ} {t : ℝ} (ht : t ≠ 0)
    {U : Fin 7 → ℝ[X]} (hU : boundedBasis s p le_rfl U)
    {P : ℝ[X]} (h : Rank32.wire s (fun j => C (p j)) X = target P t)
    (hL : LinearIndependent ℝ (lastBasis U P t)) :
    Submodule.span ℝ (range (lastBasis U P t)) = finalSpace s (dilateWireParams s t⁻¹ p) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [lastBasis,appendLast,Fin.range_snoc,Submodule.span_insert,rescaled_span ht hU]
    refine sup_le (Submodule.span_le.mpr ?_) (rows_in_final ..)
    rintro _ (rfl : _ = _)
    exact rescaled_output ht h
  rw [finalSpace,finrank_span_eq_card hL,finrank_span_eq_card (linearIndependent_wireBasis35 s _)]

theorem tilted_output_tendsto (P : ℝ[X]) :
    Tendsto (fun t : ℝ => polyToE32 (P + C t * X^32)) (𝓝[≠] (0:ℝ)) (𝓝 (polyToE32 P)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  change Tendsto (fun t : ℝ => (P + C t * X^32).coeff k.val) _ (𝓝 (P.coeff k.val))
  simp only [coeff_add,coeff_C_mul]
  have hg : Tendsto (fun t : ℝ => P.coeff k.val + t * (X^32 : ℝ[X]).coeff k.val)
      (𝓝[≠] (0:ℝ)) (𝓝 (P.coeff k.val + 0 * (X^32 : ℝ[X]).coeff k.val)) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
  simpa using hg

theorem final_limit {s : Rank32.Shape} {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 31)
    {p : ℝ → Fin 35 → ℝ} {U : ℝ → Fin 7 → ℝ[X]}
    (hu : ∀ᶠ t in 𝓝[≠] (0:ℝ), boundedBasis s (p t) le_rfl (U t))
    (hw : ∀ᶠ t in 𝓝[≠] (0:ℝ), Rank32.wire s (fun j => C (p t j)) X = target P t) :
    (∀ᶠ t in 𝓝[≠] (0:ℝ), projectsOnto (project (lastBasis (U t) P t))
      (finalSpace s (dilateWireParams s t⁻¹ (p t)))) ∧
    Tendsto (fun t => project (lastBasis (U t) P t)) (𝓝[≠] (0:ℝ))
      (𝓝 (project (appendLast (standard 7) (polyToE32 P)))) ∧
    projectsOnto (project (appendLast (standard 7) (polyToE32 P)))
      (DegreeDrop.plane (polyToE32 P)) := by
  have hF : Tendsto (fun t => rescaled t (U t)) (𝓝[≠] (0:ℝ)) (𝓝 (standard 7)) :=
    tendsto_pi_nhds.mpr (prefix_limit hu)
  have hL := append_independent hP hd
  have ht := append_tendsto hF (tilted_output_tendsto P)
  refine ⟨?_,project_limit hL ht,?_⟩
  · filter_upwards [hu,hw,ht.eventually hL.eventually,self_mem_nhdsWithin] with t hu' hw' hl ht'
    rw [←last_basis_span ht' hu' hw' hl]
    exact project_is_orthogonal hl
  rw [←append_span]
  exact project_is_orthogonal hL

#print axioms finalSpace
#print axioms appendLast
#print axioms append_tendsto
#print axioms append_independent
#print axioms append_span
#print axioms rows_in_final
#print axioms rescaled_output
#print axioms lastBasis
#print axioms last_basis_span
#print axioms tilted_output_tendsto
#print axioms final_limit
end
end MultiplicationBudget.DropUnion.LowFlags
