module

public import LogRank.Features
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Pi

/-! A separating polynomial exists precisely when the corresponding
feature row is outside the span of the rows on the zero set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type}

/-- Separation from the span of any subset of rows by one column
combination. Only the column index type needs to be finite. -/
theorem row_span_separation [Fintype Y] (A : Matrix X Y ℝ) (T : Set X) (x : X) :
    A.row x ∉ Submodule.span ℝ (A.row '' T) ↔
      ∃ c : Y → ℝ, (∀ t ∈ T, ∑ j, A t j * c j = 0) ∧ ∑ j, A x j * c j ≠ 0 := by
  constructor
  · intro h
    obtain ⟨L,hx,hL⟩ := Submodule.exists_le_ker_of_notMem h
    let B := Pi.basisFun ℝ Y
    have he (t : X) : ∑ j, A t j * L (B j) = L (A.row t) := by
      have hh := congrArg L (B.sum_repr (A.row t))
      simpa only [B,map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr,Matrix.row_apply] using hh
    refine ⟨fun j => L (B j),fun t ht => ?_,(he x).trans_ne hx⟩
    rw [he]
    exact hL (Submodule.subset_span (Set.mem_image_of_mem A.row ht))
  rintro ⟨c,hc,hx⟩ h
  let L : (Y → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => z ⬝ᵥ c
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  have hs : Submodule.span ℝ (A.row '' T) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact hc t ht
  exact hx (hs h)

/-- A coefficient array indexed by words evaluates a polynomial of
degree at most d on each input row. -/
def featureEval [Fintype Y] (f : X → Y → Bool) (d : ℕ) (c : (Fin d → Option Y) → ℝ)
    (x : X) : ℝ :=
  ∑ w, features f d x w * c w

theorem features_separates [Fintype Y] (f : X → Y → Bool) (d : ℕ) (T : Set X) (x : X) :
    (features f d).row x ∉ Submodule.span ℝ ((features f d).row '' T) ↔
      ∃ c, (∀ t ∈ T, featureEval f d c t = 0) ∧ featureEval f d c x ≠ 0 :=
  row_span_separation (features f d) T x

theorem features_separates_one [Fintype Y] (f : X → Y → Bool) (d : ℕ) (T : Set X) (x : X) :
    (features f d).row x ∉ Submodule.span ℝ ((features f d).row '' T) ↔
      ∃ c, (∀ t ∈ T, featureEval f d c t = 0) ∧ featureEval f d c x = 1 := by
  rw [features_separates]
  constructor
  · rintro ⟨c,ht,hx⟩
    let c' w := c w / featureEval f d c x
    have he (y) : featureEval f d c' y = featureEval f d c y / featureEval f d c x := by
      simp only [featureEval,c',div_eq_mul_inv,Finset.sum_mul,mul_assoc]
    exact ⟨c',fun t h => by rw [he,ht t h,zero_div],by rw [he,div_self hx]⟩
  rintro ⟨c,ht,hx⟩
  exact ⟨c,ht,hx.trans_ne one_ne_zero⟩

/-- One functional handles all the points of a finite list at once.
At each new point, only finitely many scalar choices can destroy
a previously established nonzero evaluation. -/
theorem row_span_exact_zero_set [Finite X] [Fintype Y] (A : Matrix X Y ℝ) (T : Set X) :
    ∃ c : Y → ℝ, ∀ x, (∑ y, A x y * c y) = 0 ↔
      A.row x ∈ Submodule.span ℝ (A.row '' T) := by
  classical
  let F (c : Y → ℝ) (x : X) := ∑ y, A x y * c y
  let V := Submodule.span ℝ (A.row '' T)
  have sep (S : Finset X) : ∃ c : Y → ℝ, (∀ t ∈ T, F c t = 0) ∧
      ∀ x ∈ S, A.row x ∉ V → F c x ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp [F],by simp⟩
    | @insert x S _ ih =>
      obtain ⟨c,hc,hs⟩ := ih
      by_cases hv : A.row x ∈ V
      · refine ⟨c,hc,fun y hy h => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (h hv).elim
        exact hs y hy h
      obtain ⟨b,hb,hx⟩ := (row_span_separation A T x).mp hv
      let bad (y : X) := - F c y / F b y
      obtain ⟨a,ha⟩ := ((insert x S).image bad).exists_notMem
      let v (i : Y) := c i + a*b i
      have eval (y) : F v y = F c y + a*F b y := by
        unfold F v
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      refine ⟨v,fun t ht => ?_,fun y hy h => ?_⟩
      · have hb' : F b t = 0 := hb t ht
        rw [eval,hc t ht,hb',mul_zero,zero_add]
      rw [eval]
      by_cases hz : F b y = 0
      · rw [hz,mul_zero,add_zero]
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (hx hz).elim
        exact hs y hy h
      intro hh
      exact ha (Finset.mem_image.mpr ⟨y,hy,(div_eq_iff hz).mpr
        (eq_neg_of_add_eq_zero_right hh).symm⟩)
  let _ := Fintype.ofFinite X
  obtain ⟨c,hc,hs⟩ := sep Finset.univ
  refine ⟨c,fun x => ⟨fun he => Classical.byContradiction fun hn => hs x (Finset.mem_univ _) hn he,?_⟩⟩
  intro hm
  by_contra hn
  exact ((row_span_separation A T x).mpr ⟨c,hc,hn⟩) hm

theorem features_exact_zero_set [Finite X] [Fintype Y] (f : X → Y → Bool) (d : ℕ) (T : Set X) :
    ∃ c, ∀ x, featureEval f d c x = 0 ↔
      (features f d).row x ∈ Submodule.span ℝ ((features f d).row '' T) :=
  row_span_exact_zero_set (features f d) T

end LogRank
