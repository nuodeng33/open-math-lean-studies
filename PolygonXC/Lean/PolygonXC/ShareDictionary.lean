module

public import PolygonXC.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite families of nonnegative generators

We keep their natural column indices until the final conversion to a width bound.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Share

structure Dictionary (I G : Type) where
  row : I → G → ℝ
  nn : ∀ i g, 0 ≤ row i g

namespace Dictionary

variable {I G H K : Type}

def Represents [Fintype G] (A : Dictionary I G) (f : I → ℝ) : Prop :=
  ∃ c : G → ℝ, (∀ g, 0 ≤ c g) ∧ ∀ i, f i = ∑ g, A.row i g * c g

def join (A : Dictionary I G) (B : Dictionary I H) : Dictionary I (G ⊕ H) where
  row i := Sum.elim (A.row i) (B.row i)
  nn i := Sum.rec (A.nn i) (B.nn i)

def family (A : K → Dictionary I G) : Dictionary I (K × G) where
  row i u := (A u.1).row i u.2
  nn i u := (A u.1).nn i u.2

def ones (I : Type) : Dictionary I Unit where
  row _ _ := 1
  nn _ _ := zero_le_one

lemma represents_const {c : ℝ} (hc : 0 ≤ c) : (ones I).Represents (fun _ ↦ c) := by
  exact ⟨fun _ ↦ c, fun _ ↦ hc, fun _ ↦ by simp [ones]⟩

variable [Fintype G] [Fintype H] {A : Dictionary I G} {B : Dictionary I H}
  {f g : I → ℝ}

lemma represents_zero (D : Dictionary I G) : D.Represents 0 := by
  exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ by simp⟩

lemma Represents.join_add (hf : A.Represents f) (hg : B.Represents g) :
    (A.join B).Represents (f + g) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨Sum.elim a b, Sum.rec ha hb, fun i ↦ ?_⟩
  rw [Pi.add_apply, hfa, hgb, Fintype.sum_sum_type]
  rfl

lemma Represents.left (hf : A.Represents f) (D : Dictionary I H) :
    (A.join D).Represents f := by
  simpa only [add_zero] using hf.join_add D.represents_zero

lemma Represents.right (hf : A.Represents f) (D : Dictionary I H) :
    (D.join A).Represents f := by
  simpa only [zero_add] using D.represents_zero.join_add hf

lemma represents_family [Fintype K] (D : K → Dictionary I G) (k : K)
    (h : (D k).Represents f) : (family D).Represents f := by
  classical
  obtain ⟨c, hc, hrep⟩ := h
  refine ⟨fun t ↦ if t.1 = k then c t.2 else 0, ?_, fun i ↦ ?_⟩
  · intro t
    dsimp only
    split
    · exact hc _
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp only [family, mul_ite, mul_zero, ← Finset.ite_sum_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact hrep i

/-- Reindex the generators, padding by zero columns if necessary. -/
lemma width {J : Type} {N : ℕ} {M : I → J → ℝ} (D : Dictionary I G)
    (hcard : Fintype.card G ≤ N) (h : ∀ j, D.Represents (fun i ↦ M i j)) : Width M N := by
  let P : Dictionary I (Fin (N - Fintype.card G)) :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl⟩
  have he : Fintype.card (G ⊕ Fin (N - Fintype.card G)) = N := by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hcard]
  let e := Fintype.equivFinOfCardEq he
  refine ⟨fun i a ↦ (D.join P).row i (e.symm a), fun i a ↦ (D.join P).nn i _, fun j ↦ ?_⟩
  obtain ⟨c, hc, hrep⟩ := (h j).left P
  refine ⟨fun a ↦ c (e.symm a), fun a ↦ hc _, fun i ↦ ?_⟩
  exact (hrep i).trans (Fintype.sum_equiv e _ _ (by intro a; simp only [e.symm_apply_apply]))

end Dictionary
end PolygonXC.Share
