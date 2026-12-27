module

public import LogRank.HilbertKernel

/-!
Measurements by arbitrary real linear functionals on Boolean basis
coordinates. A nonzero chart gives all measured ratios by one system
of equations. The all-zero profile has a separate system.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Measurement

open ProductGrowth Matrix Finset
variable {X Y : Type} [Fintype X] {f : X → Y → Bool} {U : Space X} {r n : ℕ}

omit [Fintype X] in
theorem readout (c : Fin r → Y)
    (hc : Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) = columns f)
    (hu : U ≤ columns f) (w : U) :
    ∃ a : Fin r → ℝ, ∀ x, rowCode f c x ⬝ᵥ a = w.val x := by
  let M := (bitMatrix f).submatrix id c
  have hh : Submodule.span ℝ (Set.range M.col) = columns f := hc
  have he : w.val ∈ LinearMap.range M.mulVecLin := by
    rw [range_mulVecLin,hh]
    exact hu w.property
  obtain ⟨a,ha⟩ := he
  exact ⟨a,congrFun ha⟩

theorem measurements (c : Fin r → Y)
    (hc : Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) = columns f)
    (hu : U ≤ columns f) :
    ∃ A : Matrix (Fin r) (Fin (Module.finrank ℝ U)) ℝ, dim U ≤ A.rank ∧
      ∀ i, (fun x => (rowCode f c x ᵥ* A) i) ∈ U := by
  let b := Module.finBasis ℝ U
  choose v hv using fun i => readout c hc hu (b i)
  let A := Matrix.of fun j i => v i j
  let M := (bitMatrix f).submatrix id c
  have he : (M*A).col = U.subtype ∘ b := by
    funext i x
    exact hv i x
  refine ⟨A,?_,fun i => ?_⟩
  · apply le_trans _ (rank_mul_le_right M A)
    rw [← finrank_span_range_col,he,show Submodule.span ℝ (Set.range (U.subtype ∘ b)) = U
      from basis_span U]
    exact le_rfl
  have h : (fun x => (rowCode f c x ᵥ* A) i) = (b i).val := funext (hv i)
  rw [h]
  exact (b i).property

theorem scale_rank (A : Matrix (Fin r) (Fin n) ℝ) (t : ℝ) (ht : t ≠ 0) :
    A.rank ≤ (t • A).rank := by
  rw [← finrank_span_range_col,← finrank_span_range_col]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h := Submodule.smul_mem (Submodule.span ℝ (Set.range (t • A).col)) t⁻¹
    (Submodule.subset_span (Set.mem_range_self i))
  change t⁻¹ • (t • A.col i) ∈ _ at h
  rwa [inv_smul_smul₀ ht] at h

def equations (A : Matrix (Fin r) (Fin n) ℝ) (p : Option (Fin n)) (v : Fin n → ℝ) :=
  match p with
  | none => A
  | some j => v j • A - vecMulVec (A.col j) v

def chart {n : ℕ} (p : Option (Fin n)) (v : Fin n → ℝ) : Prop :=
  match p with
  | none => v = 0
  | some j => v j ≠ 0

theorem chart_exists (v : Fin n → ℝ) : ∃ p, chart p v := by
  by_cases hv : v = 0
  · exact ⟨none,hv⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  exact ⟨some j,hj⟩

theorem equations_rank (A : Matrix (Fin r) (Fin n) ℝ) {p : Option (Fin n)}
    {v : Fin n → ℝ} (hc : chart p v) : A.rank ≤ (equations A p v).rank + 1 := by
  cases p with
  | none => exact Nat.le_succ _
  | some j =>
    let B := vecMulVec (A.col j) v
    have hh := rank_sub (v j • A - B) (-B)
    rw [sub_neg_eq_add,sub_add_cancel] at hh
    have he : -B = vecMulVec (-(A.col j)) v := by ext a b; simp [B]
    exact (scale_rank A (v j) hc).trans (hh.trans
      (Nat.add_le_add_left (by rw [he]; exact rank_vecMulVec_le _ _) _))

theorem equations_hit (A : Matrix (Fin r) (Fin n) ℝ) {p : Option (Fin n)}
    {u : Fin r → ℝ} (hc : chart p (u ᵥ* A)) :
    (equations A p (u ᵥ* A))ᵀ *ᵥ u = 0 := by
  rw [mulVec_transpose]
  cases p with
  | none => exact hc
  | some j =>
    rw [equations,vecMul_sub,vecMul_smul,vecMul_vecMulVec]
    exact sub_self _

omit [Fintype X] in
theorem equations_mem (A : Matrix (Fin r) (Fin n) ℝ)
    (p : Option (Fin n)) {v : X → Fin n → ℝ}
    (hu : ∀ i, (fun x => v x i) ∈ U) (h₁ : 1 ≤ U) (i j) :
    (fun x => equations A p (v x) i j) ∈ U := by
  cases p with
  | none =>
    have h : A i j • (1 : X → ℝ) ∈ U := U.smul_mem _ (Submodule.one_le.mp h₁)
    simpa [equations,Pi.smul_def] using h
  | some l =>
    have h := U.sub_mem (U.smul_mem (A i j) (hu l)) (U.smul_mem (A i l) (hu j))
    simpa [equations,Pi.smul_def,Pi.sub_def,vecMulVec_apply,Matrix.col_apply,mul_comm] using h

end LogRank.Measurement
