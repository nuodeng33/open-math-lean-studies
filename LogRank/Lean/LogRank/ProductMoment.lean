module

public import LogRank.CapExtract
public import LogRank.ProductGrowth

/-! A single small multiplication ratio controls translated moments
on the support of a nonzero seed function. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductGrowth

open Finset Matrix Caps

variable {X I : Type} [Fintype X] [Fintype I] {d K : ℕ}
    {V U S : Space X} {v : X → I → ℝ}

omit [Fintype X] in
theorem translated (h₁ : (1 : X → ℝ) ∈ V)
    (hv : ∀ i, (fun x => v x i) ∈ V) (z t : I → ℝ) :
    (fun x => (v x-z) ⬝ᵥ t) ∈ V := by
  have h (i : I) : t i • ((fun x => v x i) - z i • (1 : X → ℝ)) ∈ V :=
    V.smul_mem _ (V.sub_mem (hv i) (V.smul_mem _ h₁))
  convert V.sum_mem (fun i (_ : i ∈ univ) => h i) using 1
  funext x
  rw [dotProduct_comm]
  simp [dotProduct,Finset.sum_apply]

/-- On the support of a nonzero multiplier, pointwise division
recovers the moment matrix from the product space. -/
theorem moment_le (h₁ : (1 : X → ℝ) ∈ V)
    (hv : ∀ i, (fun x => v x i) ∈ V) (A : Finset X)
    (a : X → ℝ) (ha : a ∈ U) (hn : ∀ x ∈ A, a x ≠ 0) (z : I → ℝ) (d : ℕ) :
    (moment (fun x : ↥A => v x.val-z) d).rank ≤ dim (V^d*U) := by
  let M := moment (fun x : ↥A => v x.val-z) d
  let p (x : ↥A) := (a x.val)⁻¹
  let L := (LinearMap.mulLeft ℝ p).comp (LinearMap.funLeft ℝ ℝ (Subtype.val : ↥A → X))
  have hspan : Submodule.span ℝ (Set.range M.col) ≤ (V^d*U).map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let t := v i.val-z
    refine ⟨_,Submodule.mul_mem_mul (V.pow_mem_pow (translated h₁ hv z t) d) ha,?_⟩
    funext x
    change (a x.val)⁻¹ * (((v x.val-z) ⬝ᵥ t)^d * a x.val) = ((v x.val-z) ⬝ᵥ t)^d
    rw [mul_comm _ (a x.val),inv_mul_cancel_left₀ (hn _ x.property)]
  change M.rank ≤ _
  rw [← finrank_span_range_col]
  exact (Submodule.finrank_mono hspan).trans (Submodule.finrank_map_le L _)

open scoped Classical in
def supp (a : X → ℝ) : Finset X := univ.filter (fun x => a x ≠ 0)

theorem mem_supp (a : X → ℝ) (x : X) : x ∈ supp a ↔ a x ≠ 0 := by
  classical
  simp [supp]

theorem control_on_support (h₁ : (1 : X → ℝ) ∈ V)
    (hv : ∀ i, (fun x => v x i) ∈ V) (hS : 0 < dim S) (hK : dim (V*S) ≤ K*dim S) :
    ∃ a ∈ S, a ≠ (0 : X → ℝ) ∧ ∀ d : ℕ, dim S ≤ 2^d →
      Control (fun x : ↥(supp a) => v x.val) d (2*K) := by
  obtain ⟨U,hu,hp,hh⟩ := small_growth _ _ hS hK
  obtain ⟨a,ha⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  refine ⟨a.val,hu a.property,fun h => ha (Subtype.ext h),fun d hd z => ?_⟩
  apply le_trans (moment_le h₁ hv _ _ a.property
    (fun x hx => (mem_supp _ _).mp hx) z d)
  refine (hh d).trans ?_
  rw [mul_pow,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hd

end LogRank.ProductGrowth
