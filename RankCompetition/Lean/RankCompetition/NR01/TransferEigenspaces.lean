module

public import RankCompetition.NR01.TransferFeedback

/-! Positive and negative eigenspaces of a single reflection
contain the row and column factors together with three coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical InnerProductSpace

namespace RankCompetition.NR01.Transfer.Feedback

variable {n r : ℕ}

lemma eigen_response {R : Mirror r} {f g : Fin r → ℝ} {c d u v : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hp : R.map (pack f c u v) = pack f c u v)
    (hm : R.map (pack (-g) d (-u) (-v)) = -pack (-g) d (-u) (-v))
    (he : c*d = u^2 + v^2) :
    Out R (c+d) (c-d) (2*u) (2*v) := by
  have hi := R.map.inner_map_map (pack f c u v) (pack (-g) d (-u) (-v))
  rw [hp,hm,inner_neg_right,pack_inner] at hi
  have hz : ∑ k, f k * g k = 0 := by
    simp only [Pi.neg_apply,mul_neg,sum_neg_distrib] at hi
    linarith
  have heq : (fun k => |(f-g) k|) = f+g := by
    funext k
    have hh := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun k _ => mul_nonneg (hf k) (hg k))).mp hz k (mem_univ _)
    rw [Pi.add_apply,Pi.sub_apply]
    rcases mul_eq_zero.mp hh with h|h
    · rw [h,zero_sub,abs_neg,abs_of_nonneg (hg _),zero_add]
    rw [h,sub_zero,abs_of_nonneg (hf _),add_zero]
  have hl := congrArg R.map (pack_sum f (-g) c u v d (-u) (-v))
  rw [map_add,hp,hm,← sub_eq_add_neg,pack_sub,sub_neg_eq_add,sub_neg_eq_add,
    sub_neg_eq_add,← two_mul,← two_mul,← sub_eq_add_neg f g,add_neg_cancel,add_neg_cancel] at hl
  exact ⟨f-g,by rw [Responds,heq];exact hl.symm⟩

lemma common_reflection (U V : Fin n → Space r)
    (h : ∀ i j, ⟪U i,V j⟫_ℝ = 0) :
    ∃ R : Mirror r, (∀ i, R.map (U i) = U i) ∧ (∀ j, R.map (V j) = -V j) := by
  let K := Submodule.span ℝ (Set.range U)
  have hV (j) : V j ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact h i j
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,zero_add]
    | smul a x _ hx => rw [inner_smul_left,hx,mul_zero]
  exact ⟨⟨K.reflection,K.reflection_involutive⟩,
    fun i => Submodule.reflection_mem_subspace_eq_self (K := K)
      (Submodule.subset_span ⟨i,rfl⟩),
    fun j => Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg (hV j)⟩

lemma eigen_add {R : Mirror r} {f g : Fin r → ℝ} {c d u v a b t : ℝ}
    (hf : R.map (pack f c u v) = t • pack f c u v)
    (hg : R.map (pack g d a b) = t • pack g d a b)
    (l : ℝ) :
    R.map (pack (l • (f+g)) (l*(c+d)) (l*(u+a)) (l*(v+b))) =
      t • pack (l • (f+g)) (l*(c+d)) (l*(u+a)) (l*(v+b)) := by
  rw [← pack_scale,← pack_sum,map_smul,map_add,hf,hg,← smul_add,smul_comm]

end RankCompetition.NR01.Transfer.Feedback
