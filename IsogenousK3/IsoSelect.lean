import IsoStar

/-! Each test reads precisely one coefficient, up to s on the mixed edge. -/
namespace Iso
open scoped Classical
open IsoMukai
variable {I R : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup R] [Module ℤ R]
  (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ) (s d : ℤ)

variable (sym : ∀ x y, B x y = B y x)

omit [Fintype I] [LinearOrder I] in
theorem pair_sym (h : ∀ x y, B x y = B y x) (x y : L R) : pair B x y = pair B y x := by
  rw [pair, pair, h]
  ring

theorem nonzero_pair {σ : Matching I} {x : I → L R} (hn : legs B σ x ≠ 0)
    (h : ∀ u v, B u v = B v u) {i : I} (hi : i ≠ σ.val i) :
    pair B (x i) (x (σ.val i)) ≠ 0 := by
  have hh (j : I) (e : j ∈ edges σ) : pair B (x j) (x (σ.val j)) ≠ 0 :=
    fun hz => hn (Finset.prod_eq_zero e hz)
  rcases lt_or_gt_of_ne hi with hlt|hlt
  · exact hh i (mem_edges.mpr hlt)
  · rw [pair_sym B h]
    simpa only [twice] using hh (σ.val i) (mem_edges.mpr (by simpa using hlt))

theorem diag_test_self {σ : Matching I} {a b : ↥(edges σ) → R}
    (ab : ∀ i k, B (a i) (b k) = if i = k then 1 else 0) :
    diagram B s d σ (test σ a b) = 1 := by
  have he : legs B σ (test σ a b) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [test_left hi, test_right hi]
    simp [pair, ab]
  have hg : singles s d σ (test σ a b) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [test_of_gap hi]
    simp [divH]
  rw [diagram, he, hg, mul_one]

include sym

theorem diag_test_eq {σ τ : Matching I} {a b : ↥(edges σ) → R}
    (ab : ∀ i k, B (a i) (b k) = if i = k then 1 else 0)
    (aa : ∀ i k, i ≠ k → B (a i) (a k) = 0)
    (hn : diagram B s d τ (test σ a b) ≠ 0) : τ = σ := by
  have he : legs B τ (test σ a b) ≠ 0 := left_ne_zero_of_mul hn
  have hg : singles s d τ (test σ a b) ≠ 0 := right_ne_zero_of_mul hn
  have left (i : I) (hi : i ∈ edges σ) : τ.val i = σ.val i := by
    have hne : i ≠ τ.val i := by
      intro g
      apply hg
      apply Finset.prod_eq_zero (mem_gaps.mpr g)
      rw [test_left hi]
      simp [divH]
    exact (test_left_unique B ab aa hi hne (nonzero_pair B he sym hne)).symm
  have moved (i : I) (hi : i ≠ σ.val i) : τ.val i = σ.val i := by
    rcases lt_or_gt_of_ne hi with hl|hl
    · exact left i (mem_edges.mpr hl)
    · have hi' := left (σ.val i) (mem_edges.mpr (by simpa using hl))
      rw [twice] at hi'
      exact τ.property.injective (by rw [twice, hi'])
  apply Subtype.ext
  funext i
  by_cases hi : i = σ.val i
  · by_cases h : i = τ.val i
    · exact h.symm.trans hi
    have hj : τ.val i = σ.val (τ.val i) := by
      by_contra h'
      have hm := moved (τ.val i) h'
      rw [twice] at hm
      exact h (σ.property.injective (hi.symm.trans hm))
    have hz := nonzero_pair B he sym h
    rw [test_of_gap (mem_gaps.mpr hi), test_of_gap (mem_gaps.mpr hj)] at hz
    simp [pair] at hz
  · exact moved i hi

theorem choose_test [Module.Free ℤ R] [Module.Finite ℤ R]
    (hu : Function.Surjective B) (hr : Module.finrank ℤ R = 20)
    (σ : Matching I) (hs : (edges σ).card ≤ 10) :
    ∃ x : I → L R, (∀ i, (x i).1 = 0) ∧ (∀ i ∈ gaps σ, x i = (0,1,0)) ∧
      (∀ τ : Matching I, diagram B s d τ x = if τ = σ then 1 else 0) := by
  obtain ⟨a,b,ab,aa⟩ := IsoFrame.exists_frame (J := ↥(edges σ)) B sym hu hr (by rwa [Fintype.card_coe])
  refine ⟨test σ a b, fun i => test_first i, fun _ h => test_of_gap h, fun τ => ?_⟩
  split
  · subst τ
    exact diag_test_self B s d ab
  · exact Classical.byContradiction (fun hn => by
      have he := diag_test_eq B s d sym ab aa hn
      contradiction)

end Iso
