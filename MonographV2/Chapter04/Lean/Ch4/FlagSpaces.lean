import Ch4.FlagProjector
import Ch4.TaylorSpace

/-! The dilated prefix through i gates has dimension i+2. Its orthogonal
projector converges to the projector onto the degree-(i+1) cap. -/
namespace MultiplicationBudget.DropUnion.LowFlags
open Polynomial Set Filter Topology
noncomputable section

def rowsSpace (s : Rank32.Shape) (p : Fin 35 → ℝ) {n : ℕ} (hn : n ≤ 7) :
    Submodule ℝ E32 := Submodule.map polyToE32 (prefixSpace s p hn)

def monomials (n : ℕ) := Submodule.span ℝ (range (standard n))

variable {s : Rank32.Shape} {p : Fin 35 → ℝ} {n : ℕ} {hn : n ≤ 7} {U : Fin n → ℝ[X]}

theorem monomials_iff (x : E32) : x ∈ monomials n ↔ ∀ k : Fin 33, n ≤ k.val → x k = 0 := by
  rw [monomials,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩ k hk
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hne : k.val ≠ j.val := by omega
    simp [standard,hne]
  intro hx
  let c : Fin n → ℝ := fun j => if h : j.val < 33 then x ⟨j.val,h⟩ else 0
  refine ⟨c,?_⟩
  funext k
  rw [Finset.sum_apply]
  by_cases h : k.val < n
  · rw [Finset.sum_eq_single ⟨k.val,h⟩]
    · simp [c,standard,k.isLt]
    · intro j _ hne
      have hj : k.val ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [standard,hj]
    simp
  rw [hx k (le_of_not_gt h)]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : k.val ≠ j.val := by omega
  simp [standard,hj]

theorem low_independent {F : Fin n → E32} (h : n ≤ 7)
    (hF : ∀ i j : Fin n, F j ⟨i.val,i.isLt.trans_le (h.trans (by decide))⟩ = if i=j then 1 else 0) :
    LinearIndependent ℝ F := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c he i
  have hh := congrFun he (⟨i.val,by omega⟩ : Fin 33)
  simpa [Finset.sum_apply,hF,mul_ite] using hh

theorem monomial_independent (h : n ≤ 7) : LinearIndependent ℝ (standard n) := by
  refine low_independent (F:=standard n) h ?_
  intro i j
  exact if_congr (show i.val = j.val ↔ i=j from Fin.val_injective.eq_iff) rfl rfl

def rescaled (t : ℝ) (U : Fin n → ℝ[X]) (m : Fin n) : E32 :=
  polyToE32 (normalized t m (U m))

theorem rescaled_independent {t : ℝ} (ht : t ≠ 0) (hU : boundedBasis s p hn U) :
    LinearIndependent ℝ (rescaled t U) := by
  refine low_independent (F:=rescaled t U) hn ?_
  intro i j
  change (normalized t j (U j)).coeff (⟨i.val,by omega⟩ : Fin 33).val = _
  rw [normalized_coeff ht hU j _,ite_eq_left i.isLt]
  exact if_congr (show i.val = j.val ↔ i=j from Fin.val_injective.eq_iff) rfl rfl

theorem rowsSpace_rank (s : Rank32.Shape) (p : Fin 35 → ℝ) (h : n ≤ 7) :
    Module.finrank ℝ (rowsSpace s p h) = n := by
  let j : Fin n → Fin 8 := fun i => ⟨i.val,by omega⟩
  have hj : Function.Injective j := fun _ _ he => Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) he)
  have hli : LinearIndependent ℝ (polyToE32 ∘ columns s p h) :=
    (linearIndependent_wireBasis35 s p).comp j hj
  rw [rowsSpace,prefixSpace,Submodule.map_span,←range_comp,finrank_span_eq_card hli,Fintype.card_fin]

theorem rescaled_span {t : ℝ} (ht : t ≠ 0) (hU : boundedBasis s p hn U) :
    Submodule.span ℝ (range (rescaled t U)) = rowsSpace s (dilateWireParams s t⁻¹ p) hn := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.mem_map_of_mem (f:=polyToE32) (normalized_mem ht (hU.1 j) j)
  rw [finrank_span_eq_card (rescaled_independent ht hU),Fintype.card_fin,rowsSpace_rank]

theorem flag_convergence {pₜ : ℝ → Fin 35 → ℝ} {Uₜ : ℝ → Fin n → ℝ[X]}
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), boundedBasis s (pₜ t) hn (Uₜ t)) :
    (∀ᶠ t in 𝓝[≠] (0:ℝ), projectsOnto (project (rescaled t (Uₜ t)))
      (rowsSpace s (dilateWireParams s t⁻¹ (pₜ t)) hn)) ∧
    Tendsto (fun t => project (rescaled t (Uₜ t))) (𝓝[≠] (0:ℝ)) (𝓝 (project (standard n))) ∧
    projectsOnto (project (standard n)) (monomials n) := by
  refine ⟨?_,?_,project_is_orthogonal (monomial_independent hn)⟩
  · filter_upwards [h,self_mem_nhdsWithin] with t hU ht
    rw [←rescaled_span ht hU]
    exact project_is_orthogonal (rescaled_independent ht hU)
  apply project_limit (monomial_independent hn)
  exact tendsto_pi_nhds.mpr (prefix_limit h)

#print axioms rowsSpace
#print axioms monomials
#print axioms monomials_iff
#print axioms low_independent
#print axioms monomial_independent
#print axioms rescaled
#print axioms rescaled_independent
#print axioms rowsSpace_rank
#print axioms rescaled_span
#print axioms flag_convergence
end
end MultiplicationBudget.DropUnion.LowFlags
