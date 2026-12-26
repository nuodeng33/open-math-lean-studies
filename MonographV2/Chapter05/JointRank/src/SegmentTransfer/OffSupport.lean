import SegmentTransfer.Residues

/-! Controls for a single ordered pair of copies. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

def allowed (l r : Fin (M m i)) : ParamIdx m i spec → Prop
  | .tmpl1 j _ _ u _ _ | .tmpl2 j _ _ u _ _ | .tmplRead _ j u _ _ => j = l ∧ u = r
  | .layerF _ _ j t | .layerG _ _ j t | .finalRead _ j t | .freeRead _ j t =>
    j = l ∧ t.val % M m i = r.val
  | _ => False

def pairSpace (spec : TemplateSpec) (l r : Fin (M m i)) : Submodule ℝ (Ctrl m i spec) where
  carrier := {v | ∀ t, v t ≠ 0 → allowed l r t}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw t ht
    by_cases h : v t = 0
    · exact hw t (by simpa [h] using ht)
    · exact hv t h
  smul_mem' := by
    intro a v hv t ht
    exact hv t (fun h => ht (by simp [h]))

variable {v : Ctrl m i spec} {l r : Fin (M m i)}

lemma null_param (hv : v ∈ pairSpace spec l r) (p : ParamIdx m i spec) (h : ¬ allowed l r p) :
    v p = 0 := by
  by_contra hne
  exact h (hv p hne)

lemma pair_eps (hv : v ∈ pairSpace spec l r) : v .eps = 0 := null_param hv _ id

lemma diag_zero {v : Ctrl m i spec} (c : Fin (S m)) (s : Fin (tail m + 1)) (q : Fin (M m i))
    (hd : ∀ j, v (.diagPiece c s q j) = 0) :
    tangent (diagPiecePoly m i spec c s q) v = 0 := by
  unfold diagPiecePoly
  rw [tan_sum]
  apply Finset.sum_eq_zero
  intro j _
  split_ifs
  · exact tangent_smul_X_eq_zero _ (hd j)
  · exact tan_zero _

lemma sparse_readF (h : Setup m i) (a b : ℝ) (hv : v ∈ pairSpace spec l r)
    (k : ℕ) (c : Fin (S m)) (q : Fin (M m i)) :
    Sparse (M m i) r.val (q=l) (tangent (readF m i spec a b k c q) v) := by
  unfold readF
  split_ifs
  · unfold tmRead
    rw [tan_sum]
    apply Sparse.sum
    intro u _
    rw [tan_sum]
    apply Sparse.sum
    intro j _
    rw [tan_sum]
    apply Sparse.sum
    intro t _
    rw [tan_var]
    apply Sparse.var (value_tmpl h _ _ _ _ _ _)
    intro hz
    have ht : q = l ∧ u = r := hv _ hz
    exact ⟨ht.1,congrArg Fin.val ht.2⟩
  · rw [tan_sum]
    apply Sparse.sum
    intro t _
    split_ifs
    · rw [tan_var]
      exact Sparse.var (value_reg h _ _ _ _) (hv _)
    · rw [tan_zero]; exact Sparse.zero
  · rw [tan_sum]
    apply Sparse.sum
    intro t _
    rw [tan_var]
    exact Sparse.var (value_reg h _ _ _ _) (hv _)

lemma sparse_readG (h : Setup m i) (a b : ℝ) (hv : v ∈ pairSpace spec l r)
    (k : ℕ) (c : Fin (S m)) (q : Fin (M m i)) :
    Sparse (M m i) r.val (q=l) (tangent (readG m i spec a b k c q) v) := by
  unfold readG
  split
  · rw [tan_sum]
    apply Sparse.sum
    intro t _
    split_ifs
    · rw [tan_var]
      exact Sparse.var (value_reg h _ _ _ _) (hv _)
    · rw [tan_zero]; exact Sparse.zero
  · rw [tan_zero]; exact Sparse.zero

lemma sparse_long (h : Setup m i) (a b : ℝ) (hv : v ∈ pairSpace spec l r)
    (k : ℕ) (hk : k ≤ K m) (c : Fin (S m)) (q : Fin (M m i)) :
    Sparse (M m i) r.val (q=l) (tangent (chainReg m i spec a b k c q) v) := by
  induction k with
  | zero =>
    rw [chainReg]
    split
    · apply tangent_tmpl h a b v (pair_eps hv)
      · intro k j u' t he
        have hx : q = l ∧ j = r := hv _ he
        exact ⟨hx.1,congrArg Fin.val hx.2⟩
      · intro k j u' t he
        have hx : q = l ∧ j = r := hv _ he
        exact ⟨hx.1,congrArg Fin.val hx.2⟩
    · rw [tan_zero]; exact Sparse.zero
  | succ k ih =>
    rw [long_step (show k < K m from hk) c q (pair_eps hv)]
    exact ((layerA_sparse _ _ _ _ _ _ _).mul
      (((ih (by omega)).C_mul _).add (sparse_readF h a b hv k c q))).add
      ((layerD_sparse _ _ _ _ _ _ _).mul (sparse_readG h a b hv k c q))

lemma sparse_raw (h : Setup m i) (a b : ℝ) (hv : v ∈ pairSpace spec l r)
    (q : Fin (M m i)) (s : Side m) :
    Sparse (M m i) r.val (q=l) (tangent (raw m i spec a b q s) v) := by
  rcases s with ⟨c,t⟩|c
  · rw [raw,piece,tangent_add,tangent_add,diag_zero c t q (fun j => null_param hv _ id),add_zero]
    apply Sparse.add _ (sparse_readF h a b hv _ c q)
    unfold headPart
    split
    · exact sparse_long h a b hv _ le_rfl c q
    · rw [tan_fixed]
      exact (layerD_sparse _ _ _ _ _ _ _).mul (sparse_readG h a b hv _ c q)
  · rw [raw,freeSide,tangent_add,tan_sum,tan_sum]
    apply Sparse.add
    · apply Sparse.sum
      intro t _
      rw [tan_var]
      exact Sparse.var (value_reg h _ _ _ _) (hv _)
    · apply Sparse.sum
      intro j _
      split_ifs
      · exact Sparse.of_eq_zero (tangent_smul_X_eq_zero _ (null_param hv _ id))
      · rw [tan_zero]; exact Sparse.zero

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
