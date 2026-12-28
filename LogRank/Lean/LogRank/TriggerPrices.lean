module

public import LogRank.SelectorCover

/-! Two disjoint cliques. Comparison within a single representation,
keeping all addresses, gates and private references fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Selector

open Finset Address
variable {X : Type} [DecidableEq X] [Fintype X] {g : X → X → Bool}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty X] {c : X ↪ (J → Bool)}

abbrev Vertex (n : ℕ) := Bool × Fin n

variable {n : ℕ} [NeZero n] {e : Vertex n ↪ (J → Bool)}

def same (x y : Vertex n) := decide (x.1 = y.1)

omit [NeZero n] in
theorem same_rank (n : ℕ) : (bitMatrix (same (n := n))).rank ≤ 2 := by
  have he : bitMatrix (same (n := n)) =
      (1 : Matrix Bool Bool ℝ).submatrix Prod.fst Prod.fst := by
    ext x y
    simp [same,Matrix.one_apply]
  rw [he]
  exact (Matrix.rank_submatrix_le _ _ _).trans (by simp)

omit [NeZero n] in
theorem same_clique (T : Finset (Vertex n)) (ht : ∀ x ∈ T, ∀ y ∈ T, same x y = true) :
    T.card ≤ n := by
  let p := fun x : ↥T => x.val.2
  have hi : Function.Injective p := by
    intro x y h
    exact Subtype.ext (Prod.ext (of_decide_eq_true (ht x x.property y y.property)) h)
  simpa using Fintype.card_le_of_injective p hi

theorem costly {K : Type} [Fintype K] {H : K → Finset (J ⊕ Vertex n)}
    (hm : ∀ k, ∃ v, Trigger (gates (read e) (word e) v) (H k))
    (hd : Describes same (addr same) (gates (read e) (word e)) H) :
    n ≤ (bitMatrix (failures (gates (read e) (word e)) H)).rank := by
  obtain ⟨T,ht,hr⟩ := unavoidable hm hd
  have hs := same_clique T ht
  simp only [Vertex,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hr
  omega

def together (_ : Unit) : Finset (J ⊕ X) := univ.image Sum.inr

theorem joint_false (c : X ↪ (J → Bool)) (x : X) (k : Unit) :
    gates (read c) (word c) x (together k) = false := by
  rw [read_control _ _ _ (by simp [together])]
  simp [together]

theorem joint_cost (c : X ↪ (J → Bool)) :
    (bitMatrix (failures (gates (read c) (word c)) together)).rank ≤ 1 :=
  (Matrix.rank_le_card_width _).trans (by simp)

theorem joint_describes (e : Vertex n ↪ (J → Bool)) :
    Describes same (addr same) (gates (read e) (word e)) together := by
  refine ⟨base e,fun x y h => Or.inl ⟨(),joint_false _ _ _,?_⟩⟩
  intro i hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  cases hx : x.1 <;> cases hy : y.1 <;> cases hz : v.1 <;>
    simp [addr,same,hx,hy,hz] at h ⊢

end LogRank.Contexts.Selector
