module

public import StructureCompetition.BinaryMode.SkewMax

/-! A list of orthogonal skew planes and a bound for the residual operator. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type*} {u : ι → E} {v : κ → E}

theorem perpendicular_union (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (ho : ∀ i j, ⟪u i,v j⟫=0) : Orthonormal ℝ (Sum.elim u v) := by
  constructor
  · rintro (i|i)
    · exact hu.1 i
    · exact hv.1 i
  rintro (i|i) (j|j) ne
  · exact hu.2 (fun e => ne (congrArg Sum.inl e))
  · exact ho _ _
  · exact (real_inner_comm (u j) (v i)).trans (ho _ _)
  · exact hv.2 (fun e => ne (congrArg Sum.inr e))

def outside (u : ι → E) := (Submodule.span ℝ (Set.range u))ᗮ

theorem mem_outside {x : E} : x∈outside u ↔ ∀ i, ⟪u i,x⟫=0 := by
  rw [outside,Submodule.mem_orthogonal]
  constructor
  · intro h i
    exact h (u i) (Submodule.subset_span (Set.mem_range_self _))
  intro h y hy
  induction hy using Submodule.span_induction with
  | mem _ hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => exact inner_zero_left _
  | add _ _ _ _ hx hy => rw [inner_add_left,hx,hy,zero_add]
  | smul a _ _ hy => rw [real_inner_smul_left,hy,mul_zero]

theorem outside_rank [FiniteDimensional ℝ E] [Fintype ι] (hu : Orthonormal ℝ u) :
    Fintype.card ι + finrank ℝ (outside u) = finrank ℝ E := by
  have h := (Submodule.span ℝ (Set.range u)).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card hu.linearIndependent] at h
  exact h

variable {n d : ℕ} {K : Vec n →L[ℝ] Vec n}

structure SkewSet (K : Vec n →L[ℝ] Vec n) (d : ℕ) where
  u : Fin d → Vec n
  v : Fin d → Vec n
  s : Fin d → ℝ
  τ : ℝ
  pos : 0≤τ
  upper : τ≤1
  lower : ∀ i, τ≤s i
  bound : ∀ i, s i≤1
  attains : 0<d → ∃ i, s i=τ
  hu : Orthonormal ℝ u
  hv : Orthonormal ℝ v
  ho : ∀ i j, ⟪u i,v j⟫=0
  ku : ∀ i, K (u i)=s i • v i
  kv : ∀ i, K (v i)=-(s i • u i)
  residual : ∀ x, (∀ i, ⟪u i,x⟫=0) → (∀ i, ⟪v i,x⟫=0) → ‖K x‖≤τ*‖x‖

namespace SkewSet

def rest (P : SkewSet K d) := outside (Sum.elim P.u P.v)

theorem rest_iff (P : SkewSet K d) (x : Vec n) :
    x∈P.rest ↔ (∀ i, ⟪P.u i,x⟫=0) ∧ ∀ i, ⟪P.v i,x⟫=0 := by
  rw [rest,mem_outside]
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  rintro ⟨hu,hv⟩ (i|i)
  · exact hu i
  · exact hv i

theorem rest_rank (P : SkewSet K d) : 2*d+finrank ℝ P.rest=n := by
  have h := outside_rank (perpendicular_union P.hu P.hv P.ho)
  rw [Fintype.card_sum,Fintype.card_fin,finrank_vec] at h
  rw [two_mul]
  exact h

theorem stays (P : SkewSet K d) (hk : Alternating K) (x : Vec n) (hx : x∈P.rest) :
    K x∈P.rest := by
  obtain ⟨hu,hv⟩ := (P.rest_iff x).mp hx
  apply (P.rest_iff _).mpr
  constructor <;> intro i
  · rw [real_inner_comm,skew_of_alt hk,P.ku,real_inner_smul_right,
      real_inner_comm (P.v i),hv,mul_zero,neg_zero]
  · rw [real_inner_comm,skew_of_alt hk,P.kv,inner_neg_right,real_inner_smul_right,
      real_inner_comm (P.u i),hu,mul_zero,neg_zero,neg_zero]

end SkewSet

end
end StructureCompetition.BinaryMode
