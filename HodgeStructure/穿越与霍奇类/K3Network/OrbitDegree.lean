import OrbitRank
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Degree control for the projected vector and the final determinant. -/

open Matrix MvPolynomial

namespace KSOrbit

variable {σ I J R K : Type} [CommRing K]
  [Fintype I] [Fintype J] [Fintype R] [DecidableEq R]

theorem deg_det (A : Matrix R R (MvPolynomial σ K))
    {d : ℕ} (ha : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card R * d := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro π _
  refine (totalDegree_mul _ _).trans ?_
  have hz (z : ℤ) : (z : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial σ K) z, totalDegree_C]
  rw [hz, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum
    (s := (Finset.univ : Finset R)) (fun i _ => ha (π i) i)

omit [Fintype I] [Fintype R] [DecidableEq R] in
theorem deg_product (A : Matrix I J (MvPolynomial σ K))
    (B : Matrix J R (MvPolynomial σ K))
    {a b : ℕ} (ha : ∀ i j, (A i j).totalDegree ≤ a)
    (hb : ∀ j k, (B j k).totalDegree ≤ b) (i : I) (k : R) :
    ((A * B) i k).totalDegree ≤ a + b := by
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun j _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (ha i j) (hb j k))

omit [Fintype I] in
theorem deg_vector (A : Matrix I J (MvPolynomial σ K))
    (x : J → MvPolynomial σ K)
    {a b : ℕ} (ha : ∀ i j, (A i j).totalDegree ≤ a)
    (hb : ∀ j, (x j).totalDegree ≤ b) (i : I) :
    ((A *ᵥ x) i).totalDegree ≤ a + b :=
  totalDegree_finsetSum_le fun j _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (ha i j) (hb j))

theorem deg_cramer (A : Matrix R R (MvPolynomial σ K))
    (x : R → MvPolynomial σ K)
    (ha : ∀ i j, (A i j).totalDegree ≤ 1)
    (hx : ∀ j, (x j).totalDegree ≤ 1) (i : R) :
    ((A.adjugate *ᵥ x) i).totalDegree ≤ Fintype.card R := by
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  suffices ∀ j k, (A.updateCol i x j k).totalDegree ≤ 1 by
    simpa using deg_det (A.updateCol i x) this
  intro j k
  by_cases h : k = i
  · simpa [h] using hx j
  · simpa [Matrix.updateCol_ne h] using ha j k

/-- The projected witness from an affine pencil has degree at most
    the intermediate dimension, including on the singular locus. -/
theorem deg_probe (F : Matrix R J (MvPolynomial σ K))
    (G : Matrix I R (MvPolynomial σ K)) (L : Matrix J I (MvPolynomial σ K))
    (x : I → MvPolynomial σ K)
    (hf : ∀ i j, (F i j).totalDegree ≤ 0)
    (hg : ∀ i j, (G i j).totalDegree ≤ 0)
    (hl : ∀ i j, (L i j).totalDegree ≤ 1)
    (hx : ∀ i, (x i).totalDegree ≤ 0)
    (i : I) : ((probe F G L x) i).totalDegree ≤ Fintype.card R := by
  have h1 : ∀ j k, ((F * L) j k).totalDegree ≤ 1 := deg_product F L hf hl
  have h2 : ∀ j k, ((F * L * G) j k).totalDegree ≤ 1 :=
    deg_product (F * L) G h1 hg
  have h3 : ∀ j, (((F * L) *ᵥ x) j).totalDegree ≤ 1 :=
    deg_vector (F * L) x h1 hx
  unfold probe
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    simpa using Nat.add_le_add (deg_det _ h2) (hx i)
  · simpa using deg_vector G _ hg (deg_cramer _ _ h2 h3) i

end KSOrbit