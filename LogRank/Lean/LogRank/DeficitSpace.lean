module

public import LogRank.TraceMoment

/-! The deficit witnesses are elements of the column space
augmented by constants. Taking powers counts the actual dimension
of products of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset ProductGrowth Matrix
variable {X Y I J : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {b : Bool} {K p : ℕ} {e : ℝ}

def hilbert (f : X → Y → Bool) (d : ℕ) : ℕ :=
  dim ((1 ⊔ columns f)^d)

omit [Fintype X] [Fintype Y] in
theorem power_le {V W : Space X} (h : V ≤ W) (d : ℕ) : V^d ≤ W^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ]
    exact prod_le ih h

omit [Fintype Y] in
theorem hilbert_pull [Fintype I] (l : I → X) (r : J → Y) (d : ℕ) :
    hilbert (fun i j => f (l i) (r j)) d ≤ hilbert f d := by
  apply le_trans _ (dim_pull l ((1 ⊔ columns f)^d))
  rw [pull_pow,pull_sup,pull_one,pull_columns]
  apply ProductGrowth.mono (power_le (sup_le_sup le_rfl _) d)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Submodule.subset_span ⟨r j,rfl⟩

omit [Fintype X] [Fintype Y] in
theorem error_mem (f : X → Y → Bool) (b : Bool) (y : Y) :
    (fun x => SparsePhase.error f b x y) ∈ 1 ⊔ columns f := by
  let V := 1 ⊔ columns f
  have hc : (bitMatrix f).col y ∈ V :=
    (le_sup_right : columns f ≤ V) (Submodule.subset_span (Set.mem_range_self _))
  have ho : (1:X → ℝ) ∈ V := Submodule.one_le.mp le_sup_left
  cases b
  · convert hc using 1
    funext x
    cases h : f x y <;> simp [SparsePhase.entry,h]
  convert V.sub_mem ho hc using 1
  funext x
  cases h : f x y <;> simp [SparsePhase.entry,h]

omit [Fintype X] in
theorem gap_mem (f : X → Y → Bool) (b : Bool) (K : ℕ) (e : ℝ) (T : Finset Y) :
    gap f b K e T ∈ 1 ⊔ columns f := by
  let V := 1 ⊔ columns f
  have ho : (1:X → ℝ) ∈ V := Submodule.one_le.mp le_sup_left
  have hm := V.sum_mem (fun y (_ : y ∈ T) => error_mem f b y)
  have hh := V.smul_mem ((Fintype.card Y:ℝ)⁻¹)
    (V.smul_mem (K:ℝ) (V.sub_mem (V.smul_mem (T.card:ℝ) ho) (V.smul_mem e⁻¹ hm)))
  convert hh using 1
  funext x
  simp only [gap,Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,div_eq_mul_inv]
  ring

def witness (f : X → Y → Bool) (b : Bool) (K : ℕ) (e : ℝ) (A : Finset X) (l : ℕ) :
    Matrix ↥A ↥A ℝ :=
  Matrix.of fun i j => gap f b K e (agree f b j.val) i.val ^ l

theorem witness_rank (A : Finset X) (l : ℕ) :
    (witness f b K e A l).rank ≤ hilbert f l := by
  apply le_trans _ (dim_pull (Subtype.val : ↥A → X) ((1 ⊔ columns f)^l))
  rw [← finrank_span_range_col]
  apply ProductGrowth.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨_,(1 ⊔ columns f).pow_mem_pow (gap_mem f b K e (agree f b j.val)) l,rfl⟩

end LogRank.Correlation
