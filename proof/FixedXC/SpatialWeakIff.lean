module

public import FixedXC.SpatialWeakLimit

/-! Characterization of the two-endpoint splitting mechanism. The
pentagonal prism obstructs both that mechanism and any single weakly
ordered four-coordinate model of all its valid affine tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

variable {n d : ℕ} {P : Fin n → Row (d+1)} {l u : Fin n}

/-- Both summands are nonnegative on the whole row list and the
vanishing endpoint of each summand is fixed before choosing the test. -/
def SplitsAt (P : Fin n → Row (d+1)) (l u : Fin n) : Prop :=
  ∀ f : TestForm (d+1), (∀ i, 0 ≤ f (P i)) →
    ∃ g h : TestForm (d+1), g (P l) = 0 ∧ h (P u) = 0 ∧
      (∀ i, 0 ≤ g (P i)) ∧ (∀ i, 0 ≤ h (P i)) ∧ f = g + h

private theorem supporting_form (l : Fin n) {e : Fin d ↪o Fin n} (he : SupportingRows P e) :
    ∃ f : TestForm (d+1), (∀ i, 0 ≤ f (P i)) ∧ (∀ j, f (P (e j)) = 0) ∧
      ∀ i, f (P l) * f (P i) = frontDet P e l * frontDet P e i := by
  let M := Matrix.of (P ∘ (Fin.cons l e : Fin (d+1) → Fin n))
  let g := rowForm M 0
  have eg (i) : g (P i) = frontDet P e i := by
    have hM : M.updateRow 0 (P i) = Matrix.of (P ∘ (Fin.cons i e : Fin (d+1) → Fin n)) := by
      ext j k
      cases j using Fin.cases with
      | zero => simp [Matrix.updateRow_apply]
      | succ j => simp [M,Matrix.updateRow_apply]
    exact congrArg Matrix.det hM
  have hz (j) : g (P (e j)) = 0 := by
    change (M.updateRow 0 (M j.succ)).det = 0
    exact Matrix.det_updateRow_eq_zero (Fin.succ_ne_zero j)
  rcases he with h | h
  · exact ⟨g,fun i => (h i).trans_eq (eg i).symm,hz,fun i => by rw [eg,eg]⟩
  · exact ⟨-g,fun i => by simp [eg,h i],fun j => by simp [hz],
      fun i => by simp [eg]⟩

/-- A supporting tuple missed by both ends prevents a split. The
necessity does not require the whole list to span. -/
theorem SplitsAt.signs (h : SplitsAt P l u) : EndSigns P l u := by
  intro e _ _ he
  obtain ⟨f,hf,hz,hh⟩ := supporting_form l he
  obtain ⟨g,q,hg,hq,hgn,hqn,eq⟩ := h f hf
  have hg0 (j) : g (P (e j)) = 0 := by
    have heq := hz j
    rw [eq,LinearMap.add_apply] at heq
    exact le_antisymm (by linarith only [heq,hqn (e j)]) (hgn _)
  by_cases hd : frontDet P e l = 0
  · simp [hd]
  have hu : g (P u) = 0 := by
    have hi := front_eval e hg0 l u
    rw [hg,mul_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left hd
  rw [← hh,eq,LinearMap.add_apply,LinearMap.add_apply,hu,hq,add_zero,mul_zero]

theorem split_iff_signs (hl : l.val = 0) (hu : u.val+1 = n)
    (ht : Submodule.span ℝ (Set.range P) = ⊤) :
    SplitsAt P l u ↔ EndSigns P l u :=
  ⟨SplitsAt.signs,fun h => h.split hl hu ht⟩

/-- Right multiplication changes every maximal minor by the same scalar. -/
theorem WeakOrder.right {Q : Fin n → Row (d+1)} (h : WeakOrder P)
    (T : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (ht : Matrix.of Q = Matrix.of P * T) :
    WeakOrder Q := by
  have he (e : Fin (d+1) ↪o Fin n) :
      (Matrix.of (Q ∘ e)).det = (Matrix.of (P ∘ e)).det * T.det := by
    rw [← Matrix.det_mul]
    exact congrArg Matrix.det (show Matrix.of (Q ∘ e) = Matrix.of (P ∘ e) * T by
      ext i j
      exact congrFun (congrFun ht (e i)) j)
  rcases h with hp | hp <;> rcases le_total 0 T.det with hT | hT
  · exact Or.inl fun e => (mul_nonneg (hp e) hT).trans_eq (he e).symm
  · exact Or.inr fun e => (he e).trans_le (mul_nonpos_of_nonneg_of_nonpos (hp e) hT)
  · exact Or.inr fun e => (he e).trans_le (mul_nonpos_of_nonpos_of_nonneg (hp e) hT)
  · exact Or.inl fun e => (mul_nonneg_of_nonpos_of_nonpos (hp e) hT).trans_eq (he e).symm

/-- Even if one is free to choose the factor rows, recovering all valid
affine tests from them recovers the original homogeneous row list. -/
theorem WeakOrder.of_model (h : WeakOrder P) (p : Fin n → Point d)
    (hm : ∀ j : Test p, ∃ c, ∀ i, testColumn p i j = eval (P i) c) :
    WeakOrder (homogenize p) := by
  have constant (c : ℝ) (hc : 0 ≤ c) : ∃ a, ∀ i, c = eval (P i) a := by
    obtain ⟨a,ha⟩ := hm ⟨(0,c),fun i => by simp [hc]⟩
    exact ⟨a,fun i => by simpa [testColumn] using ha i⟩
  have column (j : Fin (d+1)) : ∃ a, ∀ i, homogenize p i j = eval (P i) a := by
    cases j using Fin.cases with
    | zero => exact constant _ zero_le_one
    | succ j =>
      let M := ∑ i, |p i j|
      have hn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
      obtain ⟨b,hb⟩ := constant M hn
      let f : Point d →ₗ[ℝ] ℝ := EuclideanSpace.projₗ j
      have hp (i) : 0 ≤ f (p i) + M := by
        change 0 ≤ p i j + M
        have hh : |p i j| ≤ M :=
          Finset.single_le_sum (f := fun k => |p k j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        linarith only [neg_le_abs (p i j),hh]
      obtain ⟨a,ha⟩ := hm ⟨(f,M),hp⟩
      refine ⟨a-b,fun i => ?_⟩
      have he : p i j + M = eval (P i) a := ha i
      change p i j = ∑ k, P i k * (a k-b k)
      simp only [mul_sub,Finset.sum_sub_distrib]
      change p i j = eval (P i) a - eval (P i) b
      rw [← he,← hb,add_sub_cancel_right]
  choose a ha using column
  apply h.right (Matrix.of fun i j => a j i)
  ext i j
  exact ha j i

namespace Prism

variable {p : Fin n → Point 3}

theorem no_split (hp : convexHull ℝ (Set.range p) = body)
    (hl : l.val = 0) (hu : u.val+1 = n) : ¬ SplitsAt (homogenize p) l u :=
  fun h => no_ends hp hl hu h.signs

theorem no_single_chart (hn : 0 < n) (hp : convexHull ℝ (Set.range p) = body) :
    ¬ ∃ P : Fin n → Row 4, WeakOrder P ∧
      ∀ j : Test p, ∃ c, ∀ i, testColumn p i j = eval (P i) c := by
  rintro ⟨P,hP,hm⟩
  exact no_weak_order hn hp (hP.of_model p hm)

end Prism

end FixedXC.Spatial
