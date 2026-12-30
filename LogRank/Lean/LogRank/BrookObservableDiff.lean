module

public import LogRank.BrookObservable

/-! Weak derivatives of polynomial tests, including a moving functional. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


variable [FiniteDimensional ℝ R]

omit [Fintype J] in
theorem Tangent.prod_exists {a : ℝ → J → R} {u : J → R}
    (h : ∀ j, Tangent (fun s => a s j) (u j) t) (S : Finset J) :
    ∃ z, Tangent (fun s => ∏ j ∈ S, a s j) z t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simpa only [prod_empty] using (Tangent.const (t := t) (1:R))⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz⟩ := ih
    simp only [prod_insert hi]
    exact ⟨_,(h i).mul hz⟩

theorem Tangent.eval {a : ℝ → R} {u : R} {e : ℝ → R →ₗ[ℝ] ℝ} {v : R →ₗ[ℝ] ℝ}
    (he : Tangent e v t) (h : Tangent a u t) :
    HasDerivAt (fun s => e s (a s)) (v (a t) + e t u) t := by
  let D : (R →ₗ[ℝ] ℝ) →ₗ[ℝ] R →ₗ[ℝ] ℝ := LinearMap.id
  exact (he.bilinear h D) LinearMap.id

omit [FiniteDimensional ℝ R] in
theorem tangent_poly {a : ℝ → Tape I n → ℝ} {u : Tape I n → ℝ}
    (h : ∀ j, HasDerivAt (fun s => a s j) (u j) t) :
    Tangent (fun s => poly (a s)) (poly u) t := by
  let P (p : Tape I n) : FieldOf I := fun g => mono p g
  have he (c : Tape I n → ℝ) : poly c = ∑ j, c j • P j := by
    funext g
    rw [poly,Finset.sum_apply]
    rfl
  simp only [he]
  apply Tangent.sum
  intro j _
  simpa only [smul_zero,add_zero] using
    (Tangent.const (P j)).smul (h j)

theorem tangent_form_exists {a : ℝ → I → R} {u : I → R}
    {e : ℝ → R →ₗ[ℝ] ℝ} {v : R →ₗ[ℝ] ℝ}
    (he : Tangent e v t) (h : Tangent a u t) (c : R) (n : ℕ) :
    ∃ F : FieldOf I, Within n F ∧
      Tangent (fun s => poly (tensorRead (wordShift (e s) c) (a s) n)) F t := by
  have hh (p : Tape I n) : ∃ z, HasDerivAt
      (fun s => tensorRead (wordShift (e s) c) (a s) n p) z t := by
    obtain ⟨z,hz⟩ := Tangent.prod_exists (a := fun s j => a s (p j)) (u := u ∘ p)
      (fun j => h.coord (p j)) univ
    exact ⟨_,he.eval ((Tangent.const c).mul hz)⟩
  choose z hz using hh
  exact ⟨_,within_poly z,tangent_poly hz⟩

theorem tangent_display_exists {a : ℝ → I → R} {u : I → R}
    {e : ℝ → R →ₗ[ℝ] ℝ} {v : R →ₗ[ℝ] ℝ}
    (he : Tangent e v t) (h : Tangent a u t) (c : R) (d : ℕ) :
    ∃ F : FieldOf I, Within d F ∧ Tangent (fun s => showAt d (e s) (a s) c) F t := by
  choose Z hZ hZ' using tangent_form_exists he h c
  refine ⟨∑ n ∈ range (d+1), (n.factorial:ℝ)⁻¹ • Z n,?_,?_⟩
  · exact Within.sum _ fun n hn =>
      ((hZ n).mono (Nat.le_of_lt_succ (mem_range.mp hn))).smul_real _
  · simp only [showAt,← Complex.ofReal_inv]
    apply Tangent.sum
    intro n _
    exact (hZ' n).scale _

end LogRank.Square.Fast.Brook
