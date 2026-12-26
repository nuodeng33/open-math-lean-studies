module

public import ProjectiveSections.Segre

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open Module IsLocalRing

variable {K σ τ : Type} [Field K] [CharZero K] {O B : ValuationSubring K}
  {S : Directions K} [LinearOrder σ] [LinearOrder τ]
  {x : σ → K} {y : τ → K} {i : σ} {j : τ}

def reduction (h : Leading B x i) (s : σ) := red B (x s/x i) (h.integral s)

omit [CharZero K] in
lemma reduction_one (h : Leading B x i) : reduction h i = 1 :=
  (red_eq_of_eq _ B.one_mem (div_self h.nz)).trans (red_one B)

omit [CharZero K] in
lemma reduction_above (h : Leading B x i) {s : σ} (hs : i < s) :
    reduction h s = 0 := (red_zero _).mpr (h.small _ hs)

lemma segre_point (e : Above O S B) (a : Leading B x i) (b : Leading B y j) :
    Point (forms O S (segre x y)) (nullIdeal O S) B (x i*y j) := by
  refine point_of_ratios e (subset_span ⟨(i,j),rfl⟩) (mul_ne_zero a.nz b.nz) ?_
  intro u
  rw [segre,mul_div_mul_comm]
  exact B.toSubring.mul_mem (a.integral _) (b.integral _)

lemma segre_read (e : Above O S B) (a : Leading B x i) (b : Leading B y j) :
    atPoint (segre_point e a b) = segre (reduction a) (reduction b) := by
  funext u
  exact red_product _ (a.integral _) (b.integral _) (mul_div_mul_comm ..)

variable [Fintype σ] [Fintype τ]

/-- Both factors retain the projected rank up to their two independent
scalar normalizations. No prescribed initial leading coordinates. -/
theorem pair_survival (rational : Rational O) (S : Directions K)
    (hx : ∃ i, x i ≠ 0) (hy : ∃ j, y j ≠ 0) :
    ∃ (B : ValuationSubring K) (e : Above O S B) (rat : Rational B),
      let _ := rat.characteristic
      ∃ (i : σ) (j : τ) (a : Leading B x i) (b : Leading B y j),
      joint S x y ≤ joint (relative e) (reduction a) (reduction b) + 2 := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  obtain ⟨L,e,rat,good⟩ := survive rational S
    (show ∃ u, segre x y u ≠ 0 from ⟨(s,t),mul_ne_zero hs ht⟩)
  have := rat.characteristic
  obtain ⟨i,a⟩ := leading L (show ∃ i, x i ≠ 0 from ⟨s,hs⟩)
  obtain ⟨j,b⟩ := leading L (show ∃ j, y j ≠ 0 from ⟨t,ht⟩)
  refine ⟨L,e,rat,i,j,a,b,?_⟩
  have bound := good _ (segre_point e a b)
  rw [segre_read e a b] at bound
  have one := segre_lower S hs ht
  have two := segre_le (relative e) (reduction a) (reduction b)
  omega

end
end MultiplicationBudget.ProjectiveSections
