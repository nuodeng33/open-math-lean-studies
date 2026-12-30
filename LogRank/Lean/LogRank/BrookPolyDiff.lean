module

public import LogRank.BrookPolyInduct

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

omit [Fintype I] in
theorem variableAt_hasDerivAt (i j : I) (g : I → ℂ) :
    HasDerivAt (fun z : ℂ => variableAt j (g + Pi.single i z))
        (if i=j then 1 else 0) 0 := by
  by_cases h : i = j
  · subst j
    simpa [variableAt] using (hasDerivAt_id' (0:ℂ)).const_add (g i)
  simpa [variableAt,Pi.single_apply,h,Ne.symm h] using hasDerivAt_const (0:ℂ) (g j)

theorem Within.diff (hf : Within k F) (i : I) (g : I → ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => F (g + Pi.single i z)) 0 := by
  refine hf.by_letter (fun _ U =>
    DifferentiableAt ℂ (fun z : ℂ => U (g + Pi.single i z)) 0) ?_ ?_ ?_
  · exact fun _ _ => differentiableAt_const _
  · exact fun _ _ hu hv => hu.add hv
  exact fun j _ hu => (variableAt_hasDerivAt i j g).differentiableAt.mul hu

theorem Within.hasDeriv (hf : Within k F) (i : I) (g : I → ℂ) :
    HasDerivAt (fun z : ℂ => F (g + Pi.single i z)) (part i F g) 0 :=
  (hf.diff i g).hasDerivAt

omit [Fintype I] in
theorem part_variableAt (i j : I) :
    part i (variableAt j) = if i=j then 1 else 0 := by
  funext g
  rw [part,(variableAt_hasDerivAt i j g).deriv]
  split <;> rfl

omit [Fintype I] in
theorem part_const (i : I) (c : ℂ) :
    part i (fun _ => c) = 0 := by
  funext g
  exact (hasDerivAt_const (0:ℂ) c).deriv

omit [Fintype I] in
theorem part_zero (i : I) : part i (0 : FieldOf I) = 0 := part_const i 0

theorem part_add (i : I) (hf : Within k F) (hg : Within m G) :
    part i (F+G) = part i F + part i G := by
  funext g
  exact ((hf.hasDeriv i g).add (hg.hasDeriv i g)).deriv

theorem part_sub (i : I) (hf : Within k F) (hg : Within m G) :
    part i (F-G) = part i F - part i G := by
  funext g
  exact ((hf.hasDeriv i g).sub (hg.hasDeriv i g)).deriv

theorem part_mul (i : I) (hf : Within k F) (hg : Within m G) :
    part i (F*G) = part i F*G + F*part i G := by
  funext g
  have hp := ((hf.hasDeriv i g).mul (hg.hasDeriv i g)).deriv
  simp only [Pi.single_zero,add_zero] at hp
  exact hp

theorem part_smul (i : I) (hf : Within k F) (c : ℂ) :
    part i (c • F) = c • part i F := by
  funext g
  exact ((hf.hasDeriv i g).const_mul c).deriv

theorem part_sum (i : I) (s : Finset J) {X : J → FieldOf I}
    (hx : ∀ j ∈ s, Within k (X j)) :
    part i (∑ j ∈ s, X j) = ∑ j ∈ s, part i (X j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,part_zero]
  | @insert j s hj ih =>
    have ht (a : J) (ha : a ∈ s) := hx a (mem_insert_of_mem ha)
    rw [sum_insert hj,sum_insert hj,part_add i (hx j (mem_insert_self _ _))
      (Within.sum s ht),ih ht]

end LogRank.Square.Fast.Brook
