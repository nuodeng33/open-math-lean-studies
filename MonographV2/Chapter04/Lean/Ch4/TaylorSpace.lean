import Ch4.PrefixTaylor
import DropUnion.TaylorSphereLimits

/-! The low-row isomorphisms act on the actual spaces through each
gate. The same rescaling takes each normalized basis to the monomials. -/
namespace MultiplicationBudget.DropUnion.LowFlags
open Polynomial Set Metric Filter Topology MatrixCertificates.Dyadic
noncomputable section

def prefixSpace (s : Rank32.Shape) (p : Fin 35 → ℝ) {n : ℕ} (hn : n ≤ 7) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range (columns s p hn))

def initialRows (n : ℕ) (f : ℝ[X]) : V n := fun i => f.coeff i.val

def standard (n : ℕ) (m : Fin n) : E32 := fun k => if k.val=m.val then 1 else 0

variable {s : Rank32.Shape} {p : Fin 35 → ℝ} {n : ℕ} {hn : n ≤ 7} {U : Fin n → ℝ[X]}

theorem entries (c : V n) :
    initialRows n (∑ j, c j • columns s p hn j) = evaluateLow s p hn c := by
  funext i
  rw [initialRows,coeff_sum_finset]
  change _ = ∑ j, (columns s p hn j).coeff i.val * c j
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [poly_coeff_smul,mul_comm]

theorem isomorphism (h : Function.Bijective (evaluateLow s p hn)) :
    Function.Bijective (fun f : prefixSpace s p hn => initialRows n f.val) := by
  constructor
  · rintro ⟨f,hf⟩ ⟨g,hg⟩ he
    obtain ⟨x,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
    obtain ⟨y,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
    have hh : evaluateLow s p hn x = evaluateLow s p hn y :=
      (entries x).symm.trans (he.trans (entries y))
    exact Subtype.ext (congrArg (fun z : V n => ∑ j, z j • columns s p hn j) (h.1 hh))
  intro b
  obtain ⟨x,rfl⟩ := h.2 b
  exact ⟨⟨_,(Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨x,rfl⟩⟩,entries x⟩

theorem low_combination (hU : boundedBasis s p hn U) (c : V n) :
    initialRows n (∑ j, c j • U j) = c := by
  ext i
  simp only [initialRows,coeff_sum_finset,poly_coeff_smul,hU.2.2.1,mul_ite,mul_one,mul_zero]
  simp

theorem basis_spans (h : Function.Bijective (evaluateLow s p hn)) (hU : boundedBasis s p hn U) :
    Submodule.span ℝ (range U) = prefixSpace s p hn := by
  refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact hU.1 j)) ?_
  intro f hf
  let c := initialRows n f
  have hm : ∑ j, c j • U j ∈ prefixSpace s p hn :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hU.1 j)
  have he : (⟨_,hm⟩ : prefixSpace s p hn) = ⟨f,hf⟩ :=
    (isomorphism h).1 (low_combination hU c)
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c,congrArg Subtype.val he⟩

theorem basis_independent (hU : boundedBasis s p hn U) : LinearIndependent ℝ U := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c he i
  have h := low_combination hU c
  rw [he] at h
  exact (congrFun h.symm i).trans (coeff_zero _)

def normalized (t : ℝ) (m : Fin n) (f : ℝ[X]) : ℝ[X] :=
  (t ^ m.val)⁻¹ • f.comp (C t * X)

theorem normalized_mem {t : ℝ} (ht : t ≠ 0) {f : ℝ[X]} (hf : f ∈ prefixSpace s p hn)
    (m : Fin n) : normalized t m f ∈ prefixSpace s (dilateWireParams s t⁻¹ p) hn := by
  apply Submodule.smul_mem
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j,rfl⟩ := hf
    rw [columns,wirePolyBasis35_comp_C_mul_X s ht,←Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  | zero =>
    rw [zero_comp]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    rw [add_comp]
    exact Submodule.add_mem _ hf hg
  | smul a f _ hf =>
    rw [Polynomial.smul_eq_C_mul,mul_comp,C_comp,←Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ a hf

theorem normalized_coeff {t : ℝ} (ht : t ≠ 0) (hU : boundedBasis s p hn U)
    (m : Fin n) (k : Fin 33) :
    (normalized t m (U m)).coeff k.val =
      if k.val < n then standard n m k else (U m).coeff k.val * t ^ (k.val-m.val) := by
  rw [normalized,poly_coeff_smul,coeff_comp_C_mul_X]
  split_ifs with hk
  · have hl := hU.2.2.1 m ⟨k.val,hk⟩
    by_cases he : k.val=m.val
    · have he' : (⟨k.val,hk⟩ : Fin n)=m := Fin.ext he
      rw [ite_eq_left he'] at hl
      simp only [standard,he,↓reduceIte]
      change (U m).coeff k.val = 1 at hl
      rw [he] at hl
      rw [hl,one_mul,inv_mul_cancel₀ (pow_ne_zero _ ht)]
    have hne : (⟨k.val,hk⟩ : Fin n) ≠ m := fun h => he (congrArg Fin.val h)
    rw [ite_eq_right hne] at hl
    change (U m).coeff k.val = 0 at hl
    simp [standard,he,hl]
  rw [pow_sub₀ _ ht (by omega)]
  ring

theorem prefix_limit {pₜ : ℝ → Fin 35 → ℝ} {Uₜ : ℝ → Fin n → ℝ[X]}
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), boundedBasis s (pₜ t) hn (Uₜ t)) (m : Fin n) :
    Tendsto (fun t : ℝ => polyToE32 (normalized t m (Uₜ t m)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (standard n m)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  change Tendsto (fun t : ℝ => (normalized t m (Uₜ t m)).coeff k.val) _ _
  by_cases hk : k.val < n
  · apply tendsto_const_nhds.congr'
    filter_upwards [h,self_mem_nhdsWithin] with t ht h0
    rw [normalized_coeff h0 ht m k,ite_eq_left hk]
  have hne : k.val ≠ m.val := by omega
  have hz : standard n m k = 0 := ite_eq_right hne
  rw [hz]
  apply squeeze_zero_norm' (a:=fun t : ℝ => (42000:ℝ) * |t| ^ (k.val-m.val))
  · filter_upwards [h,self_mem_nhdsWithin] with t ht h0
    rw [normalized_coeff h0 ht m k,ite_eq_right hk,Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (ht.2.2.2 m k)
      (pow_nonneg (abs_nonneg t) _)
  have h0 : Tendsto (fun t : ℝ => (42000:ℝ) * |t| ^ (k.val-m.val))
      (𝓝 (0 : ℝ)) (𝓝 (42000 * |(0:ℝ)| ^ (k.val-m.val))) :=
    (by fun_prop : Continuous (fun t : ℝ => (42000:ℝ) * |t| ^ (k.val-m.val))).tendsto _
  simpa [zero_pow (show k.val-m.val ≠ 0 by omega)] using h0.mono_left
    (nhdsWithin_le_nhds (s:={(0 : ℝ)}ᶜ))

#print axioms prefixSpace
#print axioms initialRows
#print axioms standard
#print axioms entries
#print axioms isomorphism
#print axioms low_combination
#print axioms basis_spans
#print axioms basis_independent
#print axioms normalized
#print axioms normalized_mem
#print axioms normalized_coeff
#print axioms prefix_limit
end
end MultiplicationBudget.DropUnion.LowFlags
