module

public import FixedXC.SpatialWeakCone
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! Endpoint signs on supporting minors. No minor is assumed to be
nonzero. In odd affine dimension weak agreement of the signs on all
increasing maximal minors implies the endpoint condition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

open Module

variable {n d : ℕ} {P : Fin n → Row (d+1)} {l u : Fin n}

/-- All increasing maximal minors have one weak sign, with either
orientation permitted, including when they are all zero. -/
def WeakOrder (P : Fin n → Row (d+1)) : Prop :=
  (∀ e : Fin (d+1) ↪o Fin n, 0 ≤ (Matrix.of (P ∘ e)).det) ∨
  (∀ e : Fin (d+1) ↪o Fin n, (Matrix.of (P ∘ e)).det ≤ 0)

/-- Insert a candidate row at the front of the given increasing tuple. -/
def frontDet (P : Fin n → Row (d+1)) (e : Fin d ↪o Fin n) (i : Fin n) :=
  (Matrix.of (P ∘ (Fin.cons i e : Fin (d+1) → Fin n))).det

/-- All rows are on one closed side of the hyperplane, with the test
automatically satisfied for dependent tuples. -/
def SupportingRows (P : Fin n → Row (d+1)) (e : Fin d ↪o Fin n) :=
  (∀ i, 0 ≤ frontDet P e i) ∨ (∀ i, frontDet P e i ≤ 0)

/-- On any supporting hyperplane spanned by an interior tuple,
at least one of the endpoints lies on the hyperplane. -/
def EndSigns (P : Fin n → Row (d+1)) (l u : Fin n) : Prop :=
  ∀ e : Fin d ↪o Fin n, (∀ j, l < e j) → (∀ j, e j < u) →
    SupportingRows P e → frontDet P e l * frontDet P e u ≤ 0

private theorem snoc_strict (e : Fin d ↪o Fin n) (hu : ∀ j, e j < u) :
    StrictMono (Fin.snoc e u : Fin (d+1) → Fin n) := by
  intro i j h
  cases i using Fin.lastCases with
  | last => exact (not_lt.mpr j.le_last h).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using hu i
    | cast j =>
      rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact e.strictMono (Fin.castSucc_lt_castSucc_iff.mp h)

theorem rotate_det (e : Fin d ↪o Fin n) (u : Fin n) (odd : Odd d) :
    (Matrix.of (P ∘ (Fin.snoc e u : Fin (d+1) → Fin n))).det = -frontDet P e u := by
  let M := Matrix.of (P ∘ (Fin.cons u e : Fin (d+1) → Fin n))
  have he : Matrix.of (P ∘ (Fin.snoc e u : Fin (d+1) → Fin n)) =
      M.submatrix (finRotate (d+1)) id := by
    rw [Fin.snoc_eq_cons_rotate]
    rfl
  rw [he,Matrix.det_permute,sign_finRotate,Nat.add_sub_cancel,odd.neg_one_pow]
  simp [M,frontDet]

theorem WeakOrder.endSigns (h : WeakOrder P) (odd : Odd d) (l u : Fin n) :
    EndSigns P l u := by
  intro e hl hu _
  let i := OrderEmbedding.ofStrictMono (Fin.cons l e : Fin (d+1) → Fin n)
    (Fin.strictMono_cons.mpr ⟨hl,e.strictMono⟩)
  let j := OrderEmbedding.ofStrictMono _ (snoc_strict e hu)
  have hp : 0 ≤ frontDet P e l * (Matrix.of (P ∘ (Fin.snoc e u : Fin (d+1) → Fin n))).det := by
    rcases h with h | h
    · exact mul_nonneg (h i) (h j)
    · exact mul_nonneg_of_nonpos_of_nonpos (h i) (h j)
  rw [rotate_det _ _ odd,mul_neg,neg_nonneg] at hp
  exact hp

/-- A basis of pinned rows consists of the endpoint and d interior
zero rows. The determinant of the basis is not zero. -/
private theorem pinned_basis {f : TestForm (d+1)} (hl : l.val = 0) (hu : u.val + 1 = n)
    (hlo : 0 < f (P l)) (hup : 0 < f (P u)) (hs : pinnedSpan P l f = ⊤) :
    ∃ e : Fin d ↪o Fin n, (∀ j, l < e j) ∧ (∀ j, e j < u) ∧
      (∀ j, f (P (e j)) = 0) ∧ frontDet P e l ≠ 0 := by
  classical
  let T := pinnedRows P l f
  let b : Fin T.card ↪o Fin n := T.orderEmbOfFin rfl
  let M := Matrix.of (P ∘ b)
  have hr : M.rank = d+1 := by
    rw [← Matrix.finrank_span_range_row]
    change finrank ℝ (Submodule.span ℝ (Set.range (P ∘ b))) = d+1
    rw [Set.range_comp, show Set.range b = (T : Set (Fin n)) from T.range_orderEmbOfFin rfl]
    change finrank ℝ (pinnedSpan P l f) = d+1
    rw [hs,finrank_top]
    simp [Row]
  obtain ⟨a,ha⟩ := ordered_minor_of_full_rank (P ∘ b) hr
  let E : Fin (d+1) ↪o Fin n := a.trans b
  let e : Fin d ↪o Fin n := (Fin.succOrderEmb d).trans E
  let A := Matrix.of (P ∘ E)
  have hn : A.det ≠ 0 := ha
  have hit (i) : E i = l ∨ f (P (E i)) = 0 :=
    (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl (a i))).2
  have he (j) : l < e j := by
    have h : E 0 < e j := E.strictMono (Fin.succ_pos j)
    exact lt_of_le_of_lt (Fin.le_def.mpr (by omega)) h
  have hz (j) : f (P (e j)) = 0 := (hit j.succ).resolve_left (he j).ne'
  have hu' (j) : e j < u := by
    have hne : e j ≠ u := fun h => hup.ne' (h ▸ hz j)
    omega
  have head : E 0 = l := by
    by_contra hbad
    have zero (i) : f (A i) = 0 := by
      cases i using Fin.cases with
      | zero => exact (hit 0).resolve_left hbad
      | succ j => exact hz j
    have h := cramer_evaluation A (P l) f
    simp only [zero,mul_zero,Finset.sum_const_zero] at h
    exact mul_ne_zero hn hlo.ne' h
  have eq : (Fin.cons l e : Fin (d+1) → Fin n) = E := by
    funext i
    cases i using Fin.cases with
    | zero => exact head.symm
    | succ j => rfl
  refine ⟨e,he,hu',hz,?_⟩
  rw [frontDet,eq]
  exact hn

/-- Cramer's relation for the one column of evaluations that may be
nonzero on the chosen basis. -/
theorem front_eval {f : TestForm (d+1)} (e : Fin d ↪o Fin n)
    (hz : ∀ j, f (P (e j)) = 0) (l i : Fin n) :
    frontDet P e l * f (P i) = frontDet P e i * f (P l) := by
  let M := Matrix.of (P ∘ (Fin.cons l e : Fin (d+1) → Fin n))
  have he (j : Fin d) : f (M j.succ) = 0 := hz j
  have hM : M.updateRow 0 (P i) = Matrix.of (P ∘ (Fin.cons i e : Fin (d+1) → Fin n)) := by
    ext j k
    cases j using Fin.cases with
    | zero => simp [Matrix.updateRow_apply]
    | succ j => simp [M,Matrix.updateRow_apply]
  have h := cramer_evaluation M (P i) f
  rw [Fin.sum_univ_succ] at h
  simp only [he,mul_zero,Finset.sum_const_zero,add_zero,hM] at h
  exact h

theorem EndSigns.pinned (hs : EndSigns P l u) (hl : l.val = 0) (hu : u.val + 1 = n)
    (f : TestForm (d+1)) (hf : ∀ i, 0 ≤ f (P i))
    (hlo : 0 < f (P l)) (hup : 0 < f (P u)) : pinnedSpan P l f ≠ ⊤ := by
  intro htop
  obtain ⟨e,ha,hb,hz,hd⟩ := pinned_basis hl hu hlo hup htop
  have sup : SupportingRows P e := by
    rcases lt_or_gt_of_ne hd with h | h
    · right
      intro i
      apply nonpos_of_mul_nonpos_left _ hlo
      rw [← front_eval e hz]
      exact mul_nonpos_of_nonpos_of_nonneg h.le (hf i)
    · left
      intro i
      apply nonneg_of_mul_nonneg_left _ hlo
      rw [← front_eval e hz]
      exact mul_nonneg h.le (hf i)
  have hm := mul_nonpos_of_nonpos_of_nonneg (hs e ha hb sup) hlo.le
  rw [mul_assoc,← front_eval e hz,← mul_assoc,← sq] at hm
  exact (mul_pos (sq_pos_of_ne_zero hd) hup).not_ge hm

theorem EndSigns.split (hs : EndSigns P l u) (hl : l.val = 0) (hu : u.val + 1 = n)
    (ht : Submodule.span ℝ (Set.range P) = ⊤)
    (f : TestForm (d+1)) (hf : ∀ i, 0 ≤ f (P i)) :
    ∃ g h : TestForm (d+1), g (P l) = 0 ∧ h (P u) = 0 ∧
      (∀ i, 0 ≤ g (P i)) ∧ (∀ i, 0 ≤ h (P i)) ∧ f = g + h :=
  split_of_pinned ht (hs.pinned hl hu) f hf

end FixedXC.Spatial
