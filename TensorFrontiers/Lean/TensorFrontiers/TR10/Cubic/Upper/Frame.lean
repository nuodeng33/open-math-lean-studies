module

public import TensorFrontiers.TR10.Cubic.Upper.Multi

/-! A finite coefficient criterion, allowing a different local frame for each entry. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {ι κ α : Type} {n : ℕ}

/-- The differences of three local primitives agree on their common support. -/
def Coherent (p h : κ → α → ℂ) : Prop :=
  ∀ i j k, ∃ r s : ℂ, ∀ u, p u i ≠ 0 → p u j ≠ 0 → p u k ≠ 0 →
    h u i = h u k + r ∧ h u j = h u k + s

variable [Fintype κ]

theorem coherent_sum {c : κ → ℂ} {p h : κ → α → ℂ}
    (hp : cubes c p = 0) (hh : Coherent p h) (i j k : α) (x y z : Jet) :
    (∑ u, c u • defect (p u i • shift (h u i) x) (p u j • shift (h u j) y)
      (p u k • shift (h u k) z)) = 0 := by
  obtain ⟨r, s, hrs⟩ := hh i j k
  have hs : ∑ u, c u * p u i * p u j * p u k = 0 := congrFun (congrFun (congrFun hp i) j) k
  let d := defect (shift r x) (shift s y) z
  calc
    _ = ∑ u, (c u * p u i * p u j * p u k) • d := by
      apply Finset.sum_congr rfl
      intro u _
      rw [defect_smul, smul_smul, ← mul_assoc, ← mul_assoc]
      by_cases hi : p u i = 0
      · simp [hi]
      by_cases hj : p u j = 0
      · simp [hj]
      by_cases hk : p u k = 0
      · simp [hk]
      obtain ⟨h₁,h₂⟩ := hrs u hi hj hk
      rw [h₁, h₂, ← shift_add, ← shift_add, defect_shift]
    _ = 0 := by rw [← Finset.sum_smul, hs, zero_smul]

variable [Fintype α]

/-- A frame may change the linear rows at each Taylor degree, before shifting. -/
def frame (p h : κ → α → ℂ) (L : ι → α → Jet) (u : κ) (i : ι) : Jet :=
  ∑ a, p u a • shift (h u a) (L i a)

theorem frame_sum {c : κ → ℂ} {p h : κ → α → ℂ}
    (hp : cubes c p = 0) (hh : Coherent p h) (L : ι → α → Jet) (i j k : ι) :
    (∑ u, c u • defect (frame p h L u i) (frame p h L u j) (frame p h L u k)) = 0 := by
  simp only [frame, defect_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  exact coherent_sum hp hh a b d (L i a) (L j b) (L k d)

def jets (p A B D : κ → ι → ℂ) (u : κ) (i : ι) : Jet :=
  pack (p u i) (A u i) (B u i) (D u i)

/-- The local check only sees the first three entries of each jet. -/
def HasModels (α : Type) [Fintype α] (c : κ → ℂ) (J : κ → ι → Jet) : Prop :=
  ∀ i j k, ∃ (p h : κ → α → ℂ) (L : ι → α → Jet),
    cubes c p = 0 ∧ Coherent p h ∧
    ∀ u, Matches (J u i) (J u j) (J u k)
      (frame p h L u i) (frame p h L u j) (frame p h L u k)

def target (c : κ → ℂ) (p A B D : κ → ι → ℂ) : Cube ι := fun i j k =>
  ∑ u, c u * centre (jets p A B D u i) (jets p A B D u j) (jets p A B D u k)

theorem symmetric_target (e : Fin n ≃ ι) (c : κ → ℂ) (p A B D : κ → ι → ℂ) :
    Symmetric (encode e (target c p A B D)) := by
  apply symmetric_of_swaps
  · intro i j k
    apply Finset.sum_congr rfl
    intro u _
    rw [centre_swap₁]
  · intro i j k
    apply Finset.sum_congr rfl
    intro u _
    rw [centre_swap₂]

theorem border_of_defect (e : Fin n ≃ ι) (c : κ → ℂ) (p A B D : κ → ι → ℂ)
    (h : ∀ i j k, (∑ u, c u • defect (jets p A B D u i) (jets p A B D u j)
        (jets p A B D u k)) = 0) :
    Border (encode e (target c p A B D)) (Fintype.card κ) := by
  refine border_of_jets e c (jets p A B D)
    (fun u i => turn zeta eta (jets p A B D u i))
    (fun u i => turn eta zeta (jets p A B D u i)) _ ?_
  intro i j k
  specialize h i j k
  simp only [defect, smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
  unfold weighted
  rw [show (∑ u, c u • prod3 (jets p A B D u i) (turn zeta eta (jets p A B D u j))
    (turn eta zeta (jets p A B D u k))) = _ from h]
  funext a
  fin_cases a <;> simp [Finset.sum_apply, pack, target]

theorem border_of_local_models (e : Fin n ≃ ι) (c : κ → ℂ) (p A B D : κ → ι → ℂ)
    (h : HasModels α c (jets p A B D)) :
    Border (encode e (target c p A B D)) (Fintype.card κ) ∧
      Symmetric (encode e (target c p A B D)) := by
  refine ⟨border_of_defect e c p A B D ?_, symmetric_target e c p A B D⟩
  intro i j k
  obtain ⟨q,hq,L,hc,hco,hmatch⟩ := h i j k
  rw [← frame_sum hc hco L i j k]
  apply Finset.sum_congr rfl
  intro u _
  rw [(hmatch u).defect_eq]

end TensorFrontiers.TR10.Cubic.Upper
