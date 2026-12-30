module

public import LogRank.BrookGradDual

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.GradProof

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

theorem collect_mono {B C : Pairing I} (hf : Within k F)
    (he : ∀ {U}, Within k U → B U U ≤ C U U) :
    collect B k F F ≤ collect C k F F := by
  have h (t : ℕ) (U : FieldOf I) (hu : Within k U) :
      layers B t U U ≤ layers C t U U := by
    induction t generalizing U with
    | zero => exact he hu
    | succ t ih =>
      rw [layers_succ,layers_succ]
      exact sum_le_sum fun i _ => ih _ ((hu.part i).mono (Nat.sub_le _ _))
  unfold collect
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t F hf) (by positivity)

theorem collect_sum (s : Finset J) (B : J → Pairing I) (k : ℕ) (F G : FieldOf I) :
    collect (fun U V => ∑ j ∈ s, B j U V) k F G = ∑ j ∈ s, collect (B j) k F G := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,collect_zero]
  | @insert j s hj ih =>
    simp only [sum_insert hj,collect_add,ih]

/-- A common diagonal expansion, valid after applying the same differential
operator to the second polynomial in each constituent quadratic form. -/
def Lifted (d k : ℕ) (F G : FieldOf I) (u : FieldOf I → ℝ) (a : ℝ) : Prop :=
  ∃ B : Pairing I, collect B k F F = a ∧
    ∀ {P : FieldOf I} {T : FieldOf I → FieldOf I}, Dual d P T → B P P = u (T G)

variable {u v : FieldOf I → ℝ} {a b : ℝ}

theorem Lifted.mono (hu : Lifted d k F G u a) (hv : Lifted d k F G v b)
    (hf : Within k F) (hg : Within m G) (hk : k ≤ d)
    (he : ∀ Q : FieldOf I, Within m Q → u Q ≤ v Q) : a ≤ b := by
  obtain ⟨B,rfl,hB⟩ := hu
  obtain ⟨C,rfl,hC⟩ := hv
  refine collect_mono hf ?_
  intro P hp
  obtain ⟨T,ht⟩ := dual_exists hp hk
  rw [hB ht,hC ht]
  exact he _ (ht.stable.within hg)

theorem Lifted.add (hu : Lifted d k F G u a) (hv : Lifted d k F G v b) :
    Lifted d k F G (fun Q => u Q + v Q) (a+b) := by
  obtain ⟨B,rfl,hB⟩ := hu
  obtain ⟨C,rfl,hC⟩ := hv
  refine ⟨fun U V => B U V + C U V,collect_add _ _ _ _ _,?_⟩
  intro P T ht
  exact congrArg₂ (· + ·) (hB ht) (hC ht)

theorem Lifted.scale (hu : Lifted d k F G u a) (c : ℝ) :
    Lifted d k F G (fun Q => c * u Q) (c*a) := by
  obtain ⟨B,rfl,hB⟩ := hu
  refine ⟨fun U V => c * B U V,collect_scale _ _ _ _ _,?_⟩
  intro P T ht
  exact congrArg (c * ·) (hB ht)

theorem Lifted.sum (s : Finset J) {x : J → FieldOf I → ℝ} {y : J → ℝ}
    (hx : ∀ j, Lifted d k F G (x j) (y j)) :
    Lifted d k F G (fun Q => ∑ j ∈ s, x j Q) (∑ j ∈ s, y j) := by
  unfold Lifted at hx
  choose B hB hT using hx
  refine ⟨fun U V => ∑ j ∈ s, B j U V,?_,?_⟩
  · rw [collect_sum]
    exact sum_congr rfl fun j _ => hB j
  intro P T ht
  exact sum_congr rfl fun j _ => hT j ht

end LogRank.Square.Fast.Brook.GradProof
