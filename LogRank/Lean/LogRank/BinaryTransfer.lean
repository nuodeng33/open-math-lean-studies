module

public import LogRank.PredictorCoin

/-! The bound charges only the rank on actual inputs, allowing
arbitrary binary factorizations including repeated labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paths

open Finset Matrix
variable {X Y I : Type} {n m k r d : ℕ}

open Real
variable [Fintype X] [Fintype Y] {μ : Bits n × Bits n → ℝ} {p q : Bits n → ℝ}
    {A : Matrix X Y ℝ} {g : Forecast n}

def active (p : Bits n → ℝ) (x : Bits n) : ℝ := if 0 < p x then 1 else 0

def mask (A : Matrix X Y ℝ) (p q : Bits n → ℝ) (l : Bits n → X) (r : Bits n → Y) :=
  diagonal (active p) * A.submatrix l r * diagonal (active q)

omit [Fintype X] in
theorem mask_rank (l : Bits n → X) (r : Bits n → Y) : (mask A p q l r).rank ≤ A.rank :=
  (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (A.rank_submatrix_le _ _))

omit [Fintype X] in
theorem compare (hp : Mass p) (hq : Mass q) (he : Mass μ)
    (hxy : ∀ x y, 0 < μ (x,y) → 0 < p x ∧ 0 < q y)
    (l : Bits n → X) (r : Bits n → Y)
    (ha : ∀ x y, 0 < p x → 0 < q y → A (l x) (r y) = character x y)
    (hg : Valid g) (hl : ∀ x y, 0 < μ (x,y) → ∀ i, 0 < likelihood g i x y) :
    (∑ z, μ z * jointScore μ p q z) - (∑ z, μ z * loss (likelihood g) z) ≤
    log (A.rank : ℝ) := by
  let M := mask A p q l r
  have hpos (x y) (hx : 0 < p x) (hy : 0 < q y) : M x y = character x y := by
    simp [M,mask,diagonal_mul,mul_diagonal,active,hx,hy,ha _ _ hx hy]
  have hz (x y) : M x y = character x y ∨ M x y = 0 := by
    by_cases hx : 0 < p x
    · by_cases hy : 0 < q y
      · exact Or.inl (hpos x y hx hy)
      exact Or.inr (by simp [M,mask,mul_diagonal,active,hy])
    exact Or.inr (by simp [M,mask,diagonal_mul,mul_diagonal,active,hx])
  have h₁ (x y : Bits n) : (character x y)^2 = 1 := by
    rw [character,← prod_pow]
    apply prod_eq_one
    intro i _
    unfold phase
    split <;> norm_num
  have hm (x y) : M x y ^2 ≤ 1 := by rcases hz x y with h|h <;> simp [h,h₁]
  have hu (x y) (h : 0 < μ (x,y)) : 0 < p x ∧ 0 < q y ∧ M x y^2 = 1 :=
    ⟨(hxy x y h).1,(hxy x y h).2,by
      rw [hpos _ _ (hxy x y h).1 (hxy x y h).2,h₁]⟩
  have hv (x y) : 0 ≤ path (network g) x y * M x y := by
    rcases hz x y with h|h
    · rw [h]; exact same_sign _ _ _
    simp [h]
  have hr : 0 < M.rank := by
    obtain ⟨⟨x,y⟩,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := μ)
      (by rw [he.2];exact one_ne_zero)
    have hs := (hu x y ((he.1 _).lt_of_ne hx.symm)).2.2
    by_contra! h
    have hh := Nat.eq_zero_of_le_zero h
    rw [← Matrix.finrank_span_range_col,Submodule.finrank_eq_zero] at hh
    have hz' : M.col y ∈ Submodule.span ℝ (Set.range M.col) :=
      Submodule.subset_span (Set.mem_range_self _)
    rw [hh,Submodule.mem_bot] at hz'
    have hx' : M x y = 0 := congrFun hz' x
    simp [hx'] at hs
  exact (path_rate hg.causal (fun i x y => coin_iso (hg.1 i x y)) hp hq he hm hu hv
    (fun i x y => coin_sq (hg.1 i x y) _ _) hl).trans
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr (mask_rank l r)))

end LogRank.Paths
