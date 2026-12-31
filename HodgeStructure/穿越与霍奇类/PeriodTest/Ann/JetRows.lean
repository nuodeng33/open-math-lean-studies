import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fintype

/-! Row extraction for a nonzero determinant over a ring with zero divisors. -/
namespace SecondJet
open Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem chooseRows (D B W : Matrix ι ι R) (low : ι → Prop)
    (hD : D.det ≠ 0)
    (row : ∀ i, low i → ∀ j, D i j = (B * W) i j) :
    ∃ σ : Equiv.Perm ι, ∀ i, low i → B i (σ i) ≠ 0 := by
  classical
  let A := (detRowAlternating (n := ι) (R := R)).toMultilinearMap
  let coeff : ι → ι → R := fun i j ↦ if low i then B i j else if i = j then 1 else 0
  let rows : ι → ι → ι → R := fun i j ↦ if low i then W j else D i
  let g : ι → ι → ι → R := fun i j ↦ coeff i j • rows i j
  have eqD : (fun i ↦ ∑ j, g i j) = (D : ι → ι → R) := by
    funext i k
    by_cases hi : low i
    · simp [g, coeff, rows, hi, Finset.sum_apply, row i hi, Matrix.mul_apply]
    · have hsum : (∑ j, g i j) = D i := by simp [g, coeff, rows, hi]
      exact congrFun hsum k
  have h : A (fun i ↦ ∑ j, g i j) ≠ 0 := by
    rw [eqD]
    exact hD
  rw [A.map_sum (α := fun _ ↦ ι) g] at h
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  change A (fun i ↦ coeff i (f i) • rows i (f i)) ≠ 0 at hf
  rw [A.map_smul_univ] at hf
  change (∏ i, coeff i (f i)) * (Matrix.of fun i ↦ rows i (f i)).det ≠ 0 at hf
  have hinj : Function.Injective (fun i : Subtype low ↦ f i.val) := by
    intro i j heq
    apply Subtype.ext
    by_contra hne
    have hr : (Matrix.of fun a ↦ rows a (f a)) i.val =
        (Matrix.of fun a ↦ rows a (f a)) j.val := by
      change rows i.val (f i.val) = rows j.val (f j.val)
      simp only [rows, ite_eq_left i.property, ite_eq_left j.property, heq]
    exact hf (by rw [Matrix.det_zero_of_row_eq hne hr, mul_zero])
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Subtype low ↦ i.val) (fun i : Subtype low ↦ f i.val) Subtype.val_injective hinj
  refine ⟨σ, ?_⟩
  intro i hi hb
  have e : σ i = f i := hσ ⟨i, hi⟩
  rw [e] at hb
  have hzero : (∏ j, coeff j (f j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coeff, hi, hb])
  exact hf (by rw [hzero, zero_mul])

omit [DecidableEq ι] in
theorem allEqual (d : ℕ) (e : ι → ℕ)
    (sum : (∑ _ : ι, d) = (∑ i, e i) + ∑ i, e i)
    (σ : Equiv.Perm ι) (ge : ∀ i, d ≤ e i + e (σ i)) :
    ∀ i, e i + e (σ i) = d := by
  have h : (∑ _ : ι, d) = ∑ i, (e i + e (σ i)) := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ e, sum]
  intro i
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ ge j)).mp h i (Finset.mem_univ i)).symm

theorem matched (d : ℕ) (e : ι → ℕ)
    (pos : ∀ i, 0 < e i)
    (sum : (∑ _ : ι, d) = (∑ i, e i) + ∑ i, e i)
    (D B W : Matrix ι ι R) (hD : D.det ≠ 0)
    (neg : ∀ i j, e i + e j < d → B i j = 0)
    (row : ∀ i, e i + 1 < d → ∀ j, D i j = (B * W) i j) :
    ∃ σ : Equiv.Perm ι, ∀ i, e i + e (σ i) = d := by
  obtain ⟨σ, hσ⟩ := chooseRows D B W (fun i ↦ e i + 1 < d) hD row
  refine ⟨σ, allEqual d e sum σ ?_⟩
  intro i
  by_cases hi : e i + 1 < d
  · exact le_of_not_gt (fun h ↦ hσ i hi (neg i (σ i) h))
  · have := pos (σ i)
    omega

end SecondJet
