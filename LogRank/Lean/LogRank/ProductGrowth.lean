module

public import LogRank.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Linear Plünnecke-Petridis argument for spaces of functions.
Zero divisors are allowed. The increment is measured modulo the
previous space, including the kernel of multiplication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ProductGrowth

open Module Submodule
variable {X : Type} [Fintype X] {K : ℕ}

abbrev Space (X : Type) := Submodule ℝ (X → ℝ)

def dim (U : Space X) := finrank ℝ U

theorem mono {U V : Space X} (h : U ≤ V) : dim U ≤ dim V := finrank_mono h

theorem rank_nullity (U : Space X) (f : (X → ℝ) →ₗ[ℝ] (X → ℝ)) :
    dim (U.map f) + dim (U ⊓ LinearMap.ker f) = dim U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  exact h

/-- Exact increment modulo A, valid even when f is singular. -/
theorem increment (A U : Space X) (f : (X → ℝ) →ₗ[ℝ] (X → ℝ)) :
    dim (A ⊔ U.map f) + dim (U ⊓ A.comap f) = dim A + dim U := by
  have hx : A.comap f ⊓ LinearMap.ker f = LinearMap.ker f := by
    apply inf_eq_right.mpr
    intro x hx
    rw [mem_comap,LinearMap.mem_ker.mp hx]
    exact A.zero_mem
  have h := rank_nullity (U ⊓ A.comap f) f
  rw [inf_assoc,hx,← Submodule.map_inf_eq_map_inf_comap,inf_comm (U.map f)] at h
  have h' : dim (A ⊔ U.map f) + dim (A ⊓ U.map f) = dim A + dim (U.map f) :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  have := rank_nullity U f
  omega

def Minimal (V U : Space X) (K : ℕ) : Prop :=
  ∀ W ≤ U, dim (V*U) + K*dim W ≤ dim (V*W) + K*dim U

/-- Minimize a shifted integer dimension inside the seed space. -/
theorem minimize (V S : Space X) (hS : 0 < dim S) (hK : dim (V*S) ≤ K*dim S) :
    ∃ U ≤ S, 0 < dim U ∧ Minimal V U K := by
  classical
  let charge (U : Space X) := dim (V*U)+K*(dim S-dim U)
  let P (n : ℕ) := ∃ U ≤ S, 0 < dim U ∧ charge U = n
  have he : ∃ n, P n := ⟨_,S,le_rfl,hS,rfl⟩
  obtain ⟨U,hu,hp,hc⟩ := Nat.find_spec he
  refine ⟨U,hu,hp,fun W hw => ?_⟩
  have hle : charge U ≤ charge W := by
    rw [hc]
    by_cases hh : 0 < dim W
    · exact Nat.find_min' he ⟨W,hw.trans hu,hh,rfl⟩
    apply le_trans (Nat.find_min' he (m := charge S) ⟨S,le_rfl,hS,rfl⟩)
    simp only [charge,Nat.sub_self,mul_zero,add_zero,show dim W = 0 by omega,
      Nat.sub_zero]
    omega
  have heq (A : Space X) (ha : A ≤ S) :
      charge A + K*dim A = dim (V*A)+K*dim S := by
    unfold charge
    rw [Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel (mono ha)]
  have hh := heq U hu
  have hh' := heq W (hw.trans hu)
  omega

theorem extend (V U A : Space X) (h : Minimal V U K) (w : X → ℝ)
    (ha : dim (V*A) ≤ K*dim A) :
    let f := LinearMap.mulLeft ℝ w
    dim (V*(A ⊔ U.map f)) ≤ K*dim (A ⊔ U.map f) := by
  let f := LinearMap.mulLeft ℝ w
  let W := U ⊓ A.comap f
  have h1 : V*(U.map f) ≤ (V*U).map f := by
    apply Submodule.mul_le.mpr
    rintro x hx _ ⟨y,hy,rfl⟩
    exact ⟨x*y,mul_mem_mul hx hy,show w*(x*y) = x*(w*y) by ring⟩
  have h2 : V*W ≤ V*U ⊓ (V*A).comap f := by
    apply Submodule.mul_le.mpr
    intro x hx y hy
    refine ⟨mul_mem_mul hx hy.1,?_⟩
    change f (x*y) ∈ V*A
    rw [show f (x*y) = x*f y from mul_left_comm _ _ _]
    exact mul_mem_mul hx hy.2
  have h3 := mono h2
  have h4 : dim (V*(A ⊔ U.map f)) ≤ dim (V*A ⊔ (V*U).map f) := by
    rw [Submodule.mul_sup]
    exact mono (sup_le_sup_left h1 _)
  have h5 := increment (V*A) (V*U) f
  have h6 := congrArg (K * ·) (increment A U f)
  rw [Nat.mul_add,Nat.mul_add] at h6
  have h7 := h W inf_le_left
  change dim (V*(A ⊔ U.map f)) ≤ K*dim (A ⊔ U.map f)
  unfold W at *
  omega

/-- The same multiplier bound holds after multiplying U by an
arbitrary further space W, with no injectivity assumption. -/
theorem petridis (V U W : Space X) (h : Minimal V U K) :
    dim (V*(W*U)) ≤ K*dim (W*U) := by
  classical
  let P (n : ℕ) := ∃ A ≤ W*U, dim A = n ∧ dim (V*A) ≤ K*dim A
  have he : P 0 := ⟨⊥,bot_le,by simp [dim],by simp [dim]⟩
  obtain ⟨A,ha,hm,hA⟩ := Nat.findGreatest_spec (Nat.zero_le (dim (W*U))) he
  have hh (w : X → ℝ) (hw : w ∈ W) : U.map (LinearMap.mulLeft ℝ w) ≤ A := by
    let f := LinearMap.mulLeft ℝ w
    have hl : A ⊔ U.map f ≤ W*U := by
      refine sup_le ha ?_
      rintro _ ⟨u,hu,rfl⟩
      exact mul_mem_mul hw hu
    have hdim : dim (A ⊔ U.map f) ≤ dim A := by
      rw [hm]
      exact Nat.le_findGreatest (mono hl) ⟨_,hl,rfl,extend V U A h w hA⟩
    have hh : A = A ⊔ U.map f :=
      Submodule.eq_of_le_of_finrank_le le_sup_left hdim
    exact le_trans le_sup_right hh.ge
  have hfull : W*U ≤ A := Submodule.mul_le.mpr
    (fun w hw u hu => hh w hw ⟨u,hu,rfl⟩)
  rwa [le_antisymm hfull ha]

theorem iterated (V U : Space X) (h : Minimal V U K) (d : ℕ) :
    dim (V^d*U) ≤ K^d * dim U := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',mul_assoc,pow_succ' K,mul_assoc]
    exact (petridis V U _ h).trans (Nat.mul_le_mul_left _ ih)

theorem small_growth (V S : Space X) (hS : 0 < dim S) (hK : dim (V*S) ≤ K*dim S) :
    ∃ U ≤ S, 0 < dim U ∧ ∀ d : ℕ, dim (V^d * U) ≤ K^d * dim S := by
  obtain ⟨U,hu,hp,h⟩ := minimize V S hS hK
  exact ⟨U,hu,hp,fun d => (iterated V U h d).trans (Nat.mul_le_mul_left _ (mono hu))⟩

end LogRank.ProductGrowth
