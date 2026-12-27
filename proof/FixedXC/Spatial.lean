module

public import FixedXC.SpatialCover
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
Square-root width in rank four for ordered rows. The geometric corollary
allows any three-dimensional list whose increasing quadruples have a common
nonzero orientation. The coordinates need not lie on any prescribed curve.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedXC.Spatial

open Module PolygonXC
variable {n : ℕ} {J : Type} {P : Fin n → Row 4} {σ : ℝ}

private theorem vanish_bound (hn : 0 < n) {x : Row 4} (hx : x ≠ 0)
    (F : J → Form) (hz : ∀ j, F j x = 0) (hp : ∀ i j, 0 ≤ F j (P i)) :
    ∃ r : ℕ, (r : ℝ) ≤ 168 * Real.sqrt n + 5 ∧ Width (fun i j ↦ F j (P i)) r := by
  let K := Submodule.span ℝ ({x} : Set (Row 4))
  have hK : finrank ℝ K = 1 := finrank_span_singleton hx
  have h₀ : finrank ℝ (Row 4) = 4 := by simp [Row]
  have hd := K.finrank_quotient_add_finrank
  rw [hK,h₀] at hd
  exact quotient_width hn P K (by omega) F
    (fun j ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (hz j))) hp

private theorem ends_ne_zero (hn : 4 ≤ n) (hP : Ordered P σ)
    {l u : Fin n} (hl : l.val = 0) (hu : u.val + 1 = n) :
    P l ≠ 0 ∧ P u ≠ 0 := by
  let a : Fin n := ⟨1,by omega⟩
  let b : Fin n := ⟨2,by omega⟩
  have h := hP l a b u (by change l.val < 1; omega) (by change 1 < 2; decide)
    (by change 2 < u.val; omega)
  have hd : (mat (P l) (P a) (P b) (P u)).det ≠ 0 := (mul_ne_zero_iff.mp h.ne').2
  constructor
  · intro h
    exact hd (Matrix.det_eq_zero_of_row_eq_zero 0 (fun j ↦ congrFun h j))
  · intro h
    exact hd (Matrix.det_eq_zero_of_row_eq_zero 3 (fun j ↦ congrFun h j))

/-- Every column shares the same two endpoint projections. -/
theorem ordered_width (hn : 4 ≤ n) (hP : Ordered P σ) (F : J → Form)
    (hnn : ∀ i j, 0 ≤ F j (P i)) :
    ∃ r : ℕ, (r : ℝ) ≤ 336 * Real.sqrt n + 10 ∧ Width (fun i j ↦ F j (P i)) r := by
  let l : Fin n := ⟨0,by omega⟩
  let u : Fin n := ⟨n-1,by omega⟩
  have hl : l.val = 0 := rfl
  have hu : u.val + 1 = n := by change n-1+1 = n; omega
  obtain ⟨h₁,h₂⟩ := ends_ne_zero hn hP hl hu
  choose G H hg hh hgn hhn he using fun j ↦ split_ends hP hl hu hn (F j) (fun i ↦ hnn i j)
  obtain ⟨a,ha,hA⟩ := vanish_bound (by omega) h₁ G hg (fun i j ↦ hgn j i)
  obtain ⟨b,hb,hB⟩ := vanish_bound (by omega) h₂ H hh (fun i j ↦ hhn j i)
  refine ⟨a+b,by push_cast; linarith,?_⟩
  have sumEq : (fun i j ↦ F j (P i)) = fun i j ↦ G j (P i) + H j (P i) := by
    funext i j
    rw [he]
    rfl
  rw [sumEq]
  exact width_add hA hB

def dotForm (w : Row 4) : Form :=
  { toFun := fun z ↦ z ⬝ᵥ w
    map_add' := fun _ _ ↦ add_dotProduct _ _ _
    map_smul' := fun a z ↦ smul_dotProduct a z _ }

/-- A nonnegative matrix with an ordered rank-four signed factorization. -/
theorem ordered_matrix (hn : 4 ≤ n) (hP : Ordered P σ) (M : Matrix (Fin n) J ℝ)
    (hnn : ∀ i j, 0 ≤ M i j)
    (h : ∀ j, ∃ c : Row 4, ∀ i, M i j = ∑ k, P i k * c k) :
    ∃ r : ℕ, (r : ℝ) ≤ 336 * Real.sqrt n + 10 ∧ Width M r := by
  choose c hc using h
  have he : (fun i j ↦ dotForm (c j) (P i)) = (fun i j ↦ M i j) :=
    funext fun i ↦ funext fun j ↦ (hc j i).symm
  have hnn' (i j) : 0 ≤ dotForm (c j) (P i) := (hnn i j).trans_eq (hc j i)
  obtain ⟨r,hr,hw⟩ := ordered_width hn hP (fun j ↦ dotForm (c j)) hnn'
  rw [he] at hw
  exact ⟨r,hr,hw⟩

/-- A bounded extension of any ordered three-dimensional convex hull. -/
theorem ordered_extension (hn : 4 ≤ n) (p : Fin n → Point 3) (ho : Ordered (homogenize p) σ) :
    ∃ r : ℕ, (r : ℝ) ≤ 336 * Real.sqrt n + 10 ∧
      FixedXC.HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have h (j : Test p) : ∃ c : Row 4, ∀ i, testColumn p i j = ∑ k, homogenize p i k * c k := by
    refine ⟨Fin.cons j.val.2 (fun k ↦ j.val.1 (B k)), fun i ↦ ?_⟩
    have he : j.val.1 (p i) = ∑ k, p i k * j.val.1 (B k) := by
      have h := congrArg j.val.1 (B.sum_repr (p i)).symm
      simpa only [map_sum, map_smul, smul_eq_mul, B, EuclideanSpace.basisFun_repr] using h
    rw [Fin.sum_univ_succ]
    simp only [testColumn, homogenize, he, Fin.cons_zero, Fin.cons_succ, one_mul, add_comm]
  obtain ⟨r,hr,hw⟩ := ordered_matrix hn ho (Matrix.of (testColumn p)) (fun i j ↦ j.property i) h
  exact ⟨r,hr,formulation_of_test_width (by omega) p hw⟩

theorem ordered_bound (hn : 4 ≤ n) (p : Fin n → Point 3) (ho : Ordered (homogenize p) σ) :
    (FixedXC.extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤ 336 * Real.sqrt n + 10 := by
  obtain ⟨r,hr,h⟩ := ordered_extension hn p ho
  exact (Nat.cast_le.mpr (FixedXC.extensionComplexity_le h)).trans hr

end FixedXC.Spatial
