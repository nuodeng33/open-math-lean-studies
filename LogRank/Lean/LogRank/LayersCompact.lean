module

public import LogRank.HaloNormalize

/-! A compact convex slice of all the simultaneous column inequalities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

abbrev Pair (X : Type) := Matrix X X ℝ × Matrix X X ℝ

variable [Fintype X]

def feasible (f : X → Y → Bool) (V U : Submodule ℝ (X → ℝ)) : Set (Pair X) :=
  {q | Halo.Joint f q.1 q.2 ∧ (∀ j, q.1.col j ∈ V) ∧ (∀ j, q.2.col j ∈ U) ∧
    (∑ i, (q.1 i i + q.2 i i)) = 1}

omit [Fintype X] in
theorem line (f : X → Y → Bool) (y : Y) (E O : Matrix X X ℝ) (a b : ℝ) :
    signChange f y (a • E + b • O) = a • signChange f y E + b • signChange f y O := by
  ext i j
  simp only [signChange, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  ring

omit [Fintype X] in
theorem combine (h : Halo.Joint f E O) (k : Halo.Joint f G H) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Halo.Joint f (a • E + b • G) (a • O + b • H) := by
  refine ⟨(h.left.smul ha).add (k.left.smul hb),(h.right.smul ha).add (k.right.smul hb),?_⟩
  intro y
  rw [line, add_sub_add_comm, ← smul_sub, ← smul_sub]
  exact ((h.remainder y).smul ha).add ((k.remainder y).smul hb)

theorem convex_feasible (f : X → Y → Bool) (V U : Submodule ℝ (X → ℝ)) :
    Convex ℝ (feasible f V U) := by
  rintro q ⟨h,hv,hu,h1⟩ p ⟨k,kv,ku,k1⟩ a b ha hb hab
  refine ⟨combine h k ha hb,fun j => V.add_mem (V.smul_mem a (hv j)) (V.smul_mem b (kv j)),
    fun j => U.add_mem (U.smul_mem a (hu j)) (U.smul_mem b (ku j)),?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  simp only [sum_add_distrib] at h1 k1
  simp only [sum_add_distrib, ← Finset.mul_sum]
  linear_combination a * h1 + b * k1 + hab

theorem closed_feasible (f : X → Y → Bool) (V U : Submodule ℝ (X → ℝ)) :
    IsClosed (feasible f V U) := by
  have hp : IsClosed {A : Matrix X X ℝ | A.PosSemidef} :=
    isClosed_setOfPred_posSemidef
  unfold feasible
  have hj : IsClosed {q : Pair X | Halo.Joint f q.1 q.2} := by
    have he : {q : Pair X | Halo.Joint f q.1 q.2} =
        {q : Pair X | q.1.PosSemidef ∧ q.2.PosSemidef ∧
          ∀ y, (q.1 - signChange f y q.2).PosSemidef} := by
      ext q
      exact ⟨fun h => ⟨h.left,h.right,h.remainder⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
    rw [he]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (hp.preimage continuous_fst).inter
      ((hp.preimage continuous_snd).inter (isClosed_iInter fun y => hp.preimage ?_))
    apply continuous_matrix
    intro i j
    simp only [Matrix.sub_apply, signChange, Matrix.of_apply]
    fun_prop
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine hj.inter (IsClosed.inter (isClosed_iInter fun j => V.isClosed_of_finiteDimensional.preimage ?_)
    (IsClosed.inter (isClosed_iInter fun j => U.isClosed_of_finiteDimensional.preimage ?_)
      (isClosed_eq ?_ continuous_const)))
  · exact continuous_pi fun i => by simp only [Matrix.col_apply]; fun_prop
  · exact continuous_pi fun i => by simp only [Matrix.col_apply]; fun_prop
  · fun_prop

end LogRank.Layers
