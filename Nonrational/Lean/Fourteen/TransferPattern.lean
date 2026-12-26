module

public import Fourteen.Basic

/-!
# Incidence certificates for full-dimensional four-polytopes

The rows must separate every ordered pair of column labels and each row must touch
a column. A triangular five-by-five subpattern will certify full affine dimension.
Row labels may be an arbitrary finite type, including a subset of the original rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.Transfer

structure Certificate (n : ℕ) (F : Type) where
  incident : F → Fin n → Bool
  separates : ∀ i j, i ≠ j → ∃ f, incident f i = true ∧ incident f j = false
  touches : ∀ f, ∃ i, incident f i = true
  corners : Fin 5 → Fin n
  walls : Fin 5 → F
  triangular : ∀ i j, i ≤ j → incident (walls i) (corners j) = decide (i < j)

namespace Certificate

variable {n : ℕ} {F : Type} (C : Certificate n F)

/-- Realize the specified zero and strict positivity tests in the affine chart. -/
def Realizes (p : Fin n → Point) (L : F → Form) : Prop :=
  ∀ f i, if C.incident f i then L f (hom (p i)) = 0 else 0 < L f (hom (p i))

variable {p : Fin n → Point} {L : F → Form} (h : C.Realizes p L)

include h

lemma slack_zero {f i} (hi : C.incident f i = true) : L f (hom (p i)) = 0 := by
  simpa only [hi, ite_true] using h f i

lemma slack_pos {f i} (hi : C.incident f i = false) : 0 < L f (hom (p i)) := by
  simpa [hi] using h f i

lemma slack_nonneg (f i) : 0 ≤ L f (hom (p i)) := by
  cases he : C.incident f i with
  | false => exact (C.slack_pos h he).le
  | true => exact (C.slack_zero h he).ge

lemma slack_iff (f i) : L f (hom (p i)) = 0 ↔ C.incident f i = true := by
  refine ⟨fun he ↦ ?_, C.slack_zero h⟩
  cases hi : C.incident f i with
  | false => exact ((C.slack_pos h hi).ne' he).elim
  | true => rfl

lemma points_injective : Function.Injective p := by
  intro i j he
  by_contra hij
  obtain ⟨f, hfi, hfj⟩ := C.separates i j hij
  exact (C.slack_pos h hfj).ne' (he ▸ C.slack_zero h hfi)

/-- The sum of the forms incident at a label isolates its point. -/
lemma isolating_form [Fintype F] (i : Fin n) :
    ∃ A : Form, A (hom (p i)) = 0 ∧ ∀ j, i ≠ j → 0 < A (hom (p j)) := by
  let star := Finset.univ.filter (fun f ↦ C.incident f i)
  refine ⟨∑ f ∈ star, L f, ?_, fun j hij ↦ ?_⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero (fun _ hf ↦ C.slack_zero h (Finset.mem_filter.mp hf).2)
  · obtain ⟨f, hfi, hfj⟩ := C.separates i j hij
    rw [LinearMap.sum_apply]
    exact Finset.sum_pos' (fun k _ ↦ C.slack_nonneg h k j)
      ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩, C.slack_pos h hfj⟩

end Certificate

/-! ## The original fourteen-column certificate -/

lemma separates : ∀ i j : Fin 14, i ≠ j →
    ∃ f : Fin 20, onFace f i = true ∧ onFace f j = false := by
  decide

lemma touches : ∀ f : Fin 20, ∃ i : Fin 14, onFace f i = true := by
  decide

def corners : Fin 5 → Fin 14 := ![0, 4, 6, 3, 1]

def walls : Fin 5 → Fin 20 := ![9, 1, 0, 2, 3]

lemma triangular :
    ∀ i j, i ≤ j → onFace (walls i) (corners j) = decide (i < j) := by
  decide

def table : Certificate 14 (Fin 20) :=
  ⟨onFace, separates, touches, corners, walls, triangular⟩

variable {p : Fin 14 → Point} {L : Fin 20 → Form} (h : Pattern (hom ∘ p) L)

include h

lemma slack_zero {f i} (hi : onFace f i = true) : L f (hom (p i)) = 0 :=
  table.slack_zero (p := p) (L := L) h hi

lemma slack_pos {f i} (hi : onFace f i = false) : 0 < L f (hom (p i)) :=
  table.slack_pos (p := p) (L := L) h hi

lemma slack_nonneg (f i) : 0 ≤ L f (hom (p i)) := table.slack_nonneg h f i

lemma slack_iff (f i) : L f (hom (p i)) = 0 ↔ onFace f i = true := table.slack_iff h f i

lemma points_injective : Function.Injective p := table.points_injective h

lemma isolating_form (i : Fin 14) :
    ∃ A : Form, A (hom (p i)) = 0 ∧ ∀ j, i ≠ j → 0 < A (hom (p j)) :=
  table.isolating_form h i

end Fourteen.Transfer
