import PairScore
import Mathlib.Analysis.Convex.Contractible

/-!
The maximal rectangles of independently compatible choices are intrinsic
to the relation. They are not extra labels assigned to algorithms.
-/

open StructureCompetition Set Filter Topology Module
open scoped InnerProductSpace
noncomputable section
namespace PairExtension

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

def compatible (A B : Set (Op H)) := ∀ P ∈ A, ∀ Q ∈ B, P * Q = 0

def maximalRect (A B : Set (Op H)) :=
  compatible A B ∧ ∀ A' B', A ⊆ A' → B ⊆ B' → compatible A' B' → A' = A ∧ B' = B

def lhs (U : Op H) := {P | P * U = 0}
def rhs (U : Op H) := {Q | U * Q = Q}

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem independent (U : Op H) : compatible (lhs U) (rhs U) := by
  intro P hP Q hQ
  change P * U = 0 at hP
  change U * Q = Q at hQ
  rw [← hQ, ← mul_assoc, hP, zero_mul]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem rectangle {U : Op H} (hu : U * U = U) : maximalRect (lhs U) (rhs U) := by
  refine ⟨independent U, ?_⟩
  intro A B ha hb h
  constructor
  · exact Set.Subset.antisymm (fun P hp => h P hp U (hb hu)) ha
  · refine Set.Subset.antisymm (fun Q hq => ?_) hb
    have e := h (1 - U) (ha (show (1 - U) * U = 0 by rw [sub_mul, one_mul, hu, sub_self]))
      Q hq
    rw [sub_mul, one_mul, sub_eq_zero] at e
    exact e.symm

omit [CompleteSpace H] in
theorem classify (A B : Set (Op H)) : maximalRect A B ↔
    ∃ V : Submodule ℂ H, A = lhs V.starProjection ∧ B = rhs V.starProjection := by
  refine ⟨fun ⟨h,hm⟩ => ?_, ?_⟩
  · let V := ⨅ P : A, LinearMap.ker P.val.toLinearMap
    have hA : A ⊆ lhs V.starProjection := by
      intro P hp
      change P * V.starProjection = 0
      ext x
      have t : V ≤ LinearMap.ker P.toLinearMap := iInf_le _ (⟨P,hp⟩ : A)
      exact t (V.starProjection_apply_mem x)
    have hB : B ⊆ rhs V.starProjection := by
      intro Q hq
      change V.starProjection * Q = Q
      ext x
      apply Submodule.starProjection_eq_self_iff.mpr
      apply (Submodule.mem_iInf _).mpr
      intro P
      exact DFunLike.congr_fun (h P P.property Q hq) x
    obtain ⟨l,r⟩ := hm _ _ hA hB (independent _)
    exact ⟨V,l.symm,r.symm⟩
  · rintro ⟨V,rfl,rfl⟩
    exact rectangle (sq_proj V)

omit [CompleteSpace H] in
theorem same_future (P Q : Op H) :
    (∀ T : Op H, P * T = 0 → Q * T = 0) ↔
      LinearMap.ker P.toLinearMap ≤ LinearMap.ker Q.toLinearMap := by
  let V := LinearMap.ker P.toLinearMap
  constructor
  · intro h x hx
    have hu : P * V.starProjection = 0 := by
      ext y
      exact V.starProjection_apply_mem y
    have hy : Q (V.starProjection x) = 0 := DFunLike.congr_fun (h _ hu) x
    rw [Submodule.starProjection_eq_self_iff.mpr hx] at hy
    exact hy
  · intro h T ht
    ext x
    have m : T x ∈ LinearMap.ker P.toLinearMap := DFunLike.congr_fun ht x
    exact h m

def bare (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Set (Pair H) :=
  {y | y.1 * y.2 = 0}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem contracts (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ContractibleSpace (bare H) := by
  have hc : StarConvex ℝ (0 : Pair H) (bare H) := by
    intro y hy a b _ _ _
    change y.1 * y.2 = 0 at hy
    rw [smul_zero, zero_add]
    change (b • y.1) * (b • y.2) = 0
    rw [smul_mul_assoc, mul_smul_comm, hy, smul_zero, smul_zero]
  exact hc.contractibleSpace ⟨0,show (0 : Op H) * 0 = 0 from zero_mul _⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem after_forgetting {K : Set (bare H)} (hk : IsCompact K) (hn : K.Nonempty) :
    W_M (id : bare H → bare H) K 1 = 0 := by
  let : ContractibleSpace (bare H) := contracts H
  obtain ⟨hall,he⟩ := coarsening_id_single_strategy hk hn
  let : Nonempty (ConnectedComponents (stableCore (id : bare H → bare H))) :=
    ⟨ConnectedComponents.mk ⟨hn.some, by rw [hall]; exact Set.mem_univ _⟩⟩
  exact he

end PairExtension
