import PencilSolution

open Module Matrix PowerSeries Submodule
noncomputable section

namespace PencilRows

variable {K : Type*} [Field K] [CharZero K] {ι τ : Type*} [Fintype ι]
  (d : Derivation ℤ K K) (A : Matrix ι ι K) (Q : τ → ι → K)

def levels : ℕ := Fintype.card ι - finrank K (span K (Set.range Q))

def row (i : τ) (n : ℕ) := ((connection d A).act ())^[n] (Q i)

def dataMap : (ι → K) →ₗ[K] (τ × Fin (levels Q + 1) → K) where
  toFun v a := row d A Q a.1 a.2.val ⬝ᵥ v
  map_add' v w := by ext a; exact dotProduct_add _ _ _
  map_smul' c v := by ext a; exact dotProduct_smul _ _ _

theorem rows_iff {v : ι → K} {y : ι → PowerSeries K}
    (hy : System d A v y) :
    (∀ i, observe d (Q i) y = 0) ↔ dataMap d A Q v = 0 := by
  have hm (i : τ) (m : ℕ) :
      coeff m (observe d (Q i) y) = 0 ↔ row d A Q i m ⬝ᵥ v = 0 := by
    rw [observe_eq d A hy]
    exact reading (connection d A) (evalRow v) (expAdd_flow _ _) _ _
  have hb := finite_solution_check d A (Set.range Q) hy
  simp only [Set.forall_mem_range] at hb
  rw [hb]
  constructor
  · intro h
    funext a
    exact (hm a.1 a.2.val).mp (h a.1 a.2.val (Nat.le_of_lt_succ a.2.isLt))
  · intro h i n hn
    exact (hm i n).mpr (congrFun h (i,⟨n,Nat.lt_succ_of_le hn⟩))

variable {W : Type*} [AddCommGroup W] [Module K W] (P : (ι → K) →ₗ[K] W)

omit [CharZero K] in
theorem augment [FiniteDimensional K W] (U : Submodule K W) (x : W) :
    x ∈ U ↔ finrank K ↥(U ⊔ span K {x}) = finrank K U := by
  constructor
  · intro hx
    have h : span K {x} ≤ U := span_le.mpr (Set.singleton_subset_iff.mpr hx)
    rw [sup_eq_left.mpr h]
  · intro h
    have he : U = U ⊔ span K {x} :=
      Submodule.eq_of_le_of_finrank_le le_sup_left h.le
    rw [he]
    exact (show span K {x} ≤ U ⊔ span K {x} from le_sup_right)
      (subset_span (Set.mem_singleton _))

/-- Existence for an actual differential system, with a simultaneous linear
constraint on the initial condition. Only finite-dimensional ranks occur on the right. -/
theorem existence_iff_rank [FiniteDimensional K W] [Fintype τ] (ξ : W) :
    (∃ v y, System d A v y ∧ P v = ξ ∧ ∀ i, observe d (Q i) y = 0) ↔
    let U := LinearMap.range ((dataMap d A Q).prod P)
    finrank K ↥(U ⊔ span K {(0,ξ)}) = finrank K U := by
  dsimp only
  rw [← augment]
  constructor
  · rintro ⟨v,y,hy,hv,hobs⟩
    exact ⟨v,Prod.ext ((rows_iff d A Q hy).mp hobs) hv⟩
  · rintro ⟨v,hv⟩
    obtain ⟨y,hy,_⟩ := existence d A v
    exact ⟨v,y,hy,congrArg Prod.snd hv,(rows_iff d A Q hy).mpr (congrArg Prod.fst hv)⟩

end PencilRows
end