module

public import LogRank.Saturation
public import LogRank.SlowPower

/-!
Polynomial growth at every order on one support, including orders
much larger than the dimension of the ambient multiplier space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductGrowth

open Relations MvPolynomial Finset
variable {X T ι : Type} {U S : Space X} {n K d : ℕ}

theorem powers_of_terms (z : ι → X → ℝ) (hz : ∀ i, z i ∈ U)
    (s : Finset ι) (m : ι → ℕ) :
    (∏ i ∈ s, z i ^ m i) ∈ U^(∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty,pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,pow_add]
    exact Submodule.mul_mem_mul (U.pow_mem_pow (hz a) _) ih

theorem polynomial_in_power (h₁ : 1 ≤ U) (z : X → ι → ℝ)
    (hz : ∀ i, (fun x => z x i) ∈ U) (d : ℕ) : view z d ≤ U^d := by
  rintro w ⟨A,hA,ha⟩
  have he : w = ∑ m ∈ A.support, A.coeff m •
      (∏ i ∈ m.support, (fun x => z x i) ^ m i) := by
    funext x
    rw [← ha,eval_eq]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.prod_apply,Pi.pow_apply]
  rw [he]
  apply Submodule.sum_mem
  intro m hm
  apply Submodule.smul_mem
  have hb : ∑ i ∈ m.support, m i ≤ d := (le_totalDegree hm).trans hA
  exact Exceptional.nested h₁ hb (powers_of_terms _ hz m.support m)

variable [Fintype X] [Fintype T]

theorem power_size (U : Space X) (d : ℕ) :
    dim (U^d) ≤ (d+1)^dim U := by
  have he : U ≤ view (setting U) 1 := by
    intro w hw
    let v : U := ⟨w,hw⟩
    refine ⟨∑ i, C ((Module.finBasis ℝ U).repr v i) * MvPolynomial.X i,?_,fun x => ?_⟩
    · apply totalDegree_finsetSum_le
      intro i _
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,totalDegree_X,zero_add]
    rw [map_sum]
    simp only [map_mul,MvPolynomial.eval_C,eval_X]
    exact expand U v x
  have hh := (ProductGrowth.mono (view_power he d)).trans (view_size _ _)
  rw [mul_one,Fintype.card_fin] at hh
  exact hh

/-- Multiplication by a nonvanishing element before restriction does
not cost any dimension on the retained set. -/
theorem on_locus (l : T → X) (U : Space X) {a : X → ℝ} (ha : a ∈ S)
    (hn : ∀ x, a (l x) ≠ 0) : dim (pull l U) ≤ dim (U*S) := by
  let p (x : T) := (a (l x))⁻¹
  let L := (LinearMap.mulLeft ℝ p).comp (LinearMap.funLeft ℝ ℝ l)
  have he : pull l U ≤ (U*S).map L := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨v*a,Submodule.mul_mem_mul hv ha,?_⟩
    funext x
    change (a (l x))⁻¹ * (v (l x)*a (l x)) = v (l x)
    rw [mul_comm _ (a _),inv_mul_cancel_left₀ (hn _)]
  exact (ProductGrowth.mono he).trans (Submodule.finrank_map_le _ _)

theorem all_orders (hp : 0 < dim S) (hk : 0 < K) (hh : dim (U*S) ≤ K*dim S)
    (hn : dim (U*S) < 2^n) :
    ∃ a ∈ S, a ≠ 0 ∧ ∀ d : ℕ,
      dim ((pull (Subtype.val : ↥(supp a) → X) U)^d) ≤ (d+1)^(K*n)*dim S := by
  obtain ⟨T,ht,hp',W,_,hw,he⟩ := short_saturation hp hk hh hn
  obtain ⟨a,ha⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp'
  refine ⟨a.val,ht a.property,fun hh => ha (Subtype.ext hh),fun d => ?_⟩
  rw [← pull_pow]
  apply (on_locus _ _ a.property (fun x => (mem_supp a.val _).mp x.property)).trans
  rw [← he d]
  exact (dim_mul _ _).trans (Nat.mul_le_mul
    ((power_size _ _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hw)) (ProductGrowth.mono ht))

end LogRank.ProductGrowth
