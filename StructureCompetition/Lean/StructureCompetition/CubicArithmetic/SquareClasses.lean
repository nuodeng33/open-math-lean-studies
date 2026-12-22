module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public section
namespace StructureCompetition.CubicArithmetic

open Filter Topology

section Characters

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The action of an automorphism on a nonzero radical is multiplication by a sign. -/
theorem ratio_sign (x : K) (hx : x ≠ 0) (a : ℚ) (hs : x^2 = algebraMap ℚ K a)
    (g : K ≃ₐ[ℚ] K) : g x / x = 1 ∨ g x / x = -1 := by
  have he : (g x)^2 = x^2 := by rw [← map_pow,hs,g.commutes]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h|h
  · exact Or.inl (by rw [h,div_self hx])
  · exact Or.inr (by rw [h,neg_div,div_self hx])

noncomputable def radicalChar (x : K) (hx : x ≠ 0) (a : ℚ)
    (hs : x^2 = algebraMap ℚ K a) : (K ≃ₐ[ℚ] K) →* K where
  toFun g := g x / x
  map_one' := div_self hx
  map_mul' := by
    intro f g
    have h : f (g x / x) = g x / x := by
      rcases ratio_sign x hx a hs g with e|e <;> simp [e]
    rw [map_div₀] at h
    change f (g x) / x = f x / x * (g x / x)
    rw [← h]
    have hn : f x ≠ 0 := (map_ne_zero_iff f f.injective).mpr hx
    field_simp

variable {ι : Type*}

theorem separated_chars [IsGalois ℚ K] (x : ι → K) (a : ι → ℚ)
    (hx : ∀ i, x i ≠ 0) (hs : ∀ i, x i ^ 2 = algebraMap ℚ K (a i))
    (hd : ∀ i j, i ≠ j → x i / x j ∉ Set.range (algebraMap ℚ K)) :
    Function.Injective (fun i => radicalChar (x i) (hx i) (a i) (hs i)) := by
  intro i j h
  by_contra hn
  apply hd i j hn
  rw [← IntermediateField.mem_bot,InfiniteGalois.mem_bot_iff_fixed]
  intro g
  have he := DFunLike.congr_fun h g
  change g (x i) / x i = g (x j) / x j at he
  rw [map_div₀]
  have hn' := (map_ne_zero_iff g g.injective).mpr (hx j)
  rw [div_eq_div_iff hn' (hx j),mul_comm (x i)]
  exact (div_eq_div_iff (hx i) (hx j)).mp he

theorem independent_radicals [Fintype ι] [IsGalois ℚ K] (x : ι → K) (a : ι → ℚ)
    (hx : ∀ i, x i ≠ 0) (hs : ∀ i, x i ^ 2 = algebraMap ℚ K (a i))
    (hd : ∀ i j, i ≠ j → x i / x j ∉ Set.range (algebraMap ℚ K)) :
    LinearIndependent ℚ x := by
  let χ := fun i => radicalChar (x i) (hx i) (a i) (hs i)
  have hχ := (linearIndependent_monoidHom (K ≃ₐ[ℚ] K) K).comp χ
    (separated_chars x a hx hs hd)
  rw [Fintype.linearIndependent_iff] at hχ ⊢
  intro c h i
  have hh : (∑ j, (c j • x j) • ⇑(χ j)) = 0 := by
    funext g
    rw [Finset.sum_apply,Pi.zero_apply]
    have he := congrArg g h
    rw [map_sum,map_zero] at he
    refine (Finset.sum_congr rfl fun j _ => ?_).trans he
    change (c j • x j) * (g (x j) / x j) = g (c j • x j)
    rw [map_smul,smul_mul_assoc,mul_div_cancel₀ _ (hx j)]
  have hz : c i • x i = 0 := hχ (fun j => c j • x j) hh i
  exact (smul_eq_zero.mp hz).resolve_right (hx i)
end Characters

end StructureCompetition.CubicArithmetic
