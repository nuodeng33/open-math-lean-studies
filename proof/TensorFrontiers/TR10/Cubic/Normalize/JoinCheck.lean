module

public import TensorFrontiers.TR10.Cubic.Normalize.FaceCheck

/-! The two families of parent tables prove global and vertex-star connectivity. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TensorFrontiers.TR10.Cubic.Normalize.Sparse

variable {κ δ γ α : Type}

theorem paths_of_tree (P : κ → Prop) (R : κ → κ → Prop)
    (root : κ) (parent : κ → κ) (depth : κ → ℕ)
    (hs : ∀ u v, R u v → R v u)
    (ht : ∀ u, P u → u = root ∨
      (P (parent u) ∧ R u (parent u) ∧ depth (parent u) < depth u))
    (f g : κ) (hf : P f) (hg : P g) : Relation.ReflTransGen R f g := by
  have h (k : ℕ) (u : κ) (hu : P u) (hk : depth u < k) :
      Relation.ReflTransGen R u root ∧ Relation.ReflTransGen R root u := by
    induction k generalizing u with
    | zero => omega
    | succ k ih =>
      rcases ht u hu with rfl|⟨hp,hr,hd⟩
      · exact ⟨.refl,.refl⟩
      obtain ⟨ha,hb⟩ := ih (parent u) hp (by omega)
      exact ⟨.head hr ha, .tail hb (hs _ _ hr)⟩
  exact .trans (h _ f hf (Nat.lt_succ_self _)).1 (h _ g hg (Nat.lt_succ_self _)).2

variable [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    {p : κ → α → ℂ} {V : Submodule ℂ (α → ℂ)}
    {G : Graph κ δ γ} {C : Plan κ δ γ} {D : Atlas κ δ γ α} {F : κ → Fin 4 → α}

omit [Fintype κ] in
theorem checked_joined (ht : Tetra p V) (hp : Recorded p F)
    (he : ∀ e, edgeOk G F e = true) (htet : ∀ t, tetraOk G C D F t = true)
    (f g : κ) : Relation.ReflTransGen (Panel p) f g := by
  refine paths_of_tree (fun _ => True) (Panel p) D.root C.parent C.depth
    (fun _ _ h => h.symm) ?_ f g trivial trivial
  intro u _
  have h := htet u
  rw [tetraOk, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at h
  exact h.1.imp_right fun ⟨hd,ha⟩ => ⟨trivial, adjacent_sound ht hp he ha,hd⟩

omit [Fintype κ] [Fintype α] in
theorem check_parts (htet : ∀ t, tetraOk G C D F t = true) (t : κ) (j : Fin 4) :
    (faceOk G D F t j = true ∧ starOk G D F t j = true) ∧
      ∀ k, pairOk D F t j k = true := by
  have h := htet t
  simp only [tetraOk, Bool.and_eq_true, fourAll_iff] at h
  exact h.2 j

omit [Fintype κ] in
theorem checked_star (ht : Tetra p V) (hp : Recorded p F)
    (he : ∀ e, edgeOk G F e = true) (htet : ∀ t, tetraOk G C D F t = true)
    (i : α) (f g : κ) (hf : p f i ≠ 0) (hg : p g i ≠ 0) :
    Relation.ReflTransGen (fun u v => Panel p u v ∧ p u i ≠ 0 ∧ p v i ≠ 0) f g := by
  refine paths_of_tree (fun t => p t i ≠ 0) _ (D.starRoot i)
    (fun t => D.starParent t (locate F t i)) (fun t => D.starDepth t (locate F t i))
    (fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩) ?_ f g hf hg
  intro u hu
  obtain ⟨j,hj⟩ := (hp u i).mp hu
  have h := (check_parts htet u j).1.2
  simp only [starOk, hj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, contains_iff hp]
    at h
  exact h.imp_right fun ⟨⟨hu',ha⟩,hd⟩ => ⟨hu', ⟨adjacent_sound ht hp he ha,hu,hu'⟩,hd⟩

theorem checked_region (ht : Tetra p V) (hp : Recorded p F)
    (he : ∀ e, edgeOk G F e = true) (htet : ∀ t, tetraOk G C D F t = true)
    (hv : ∀ i, vertexOk D F i = true) :
    Region p univ univ := by
  refine ⟨⟨D.root,mem_univ _⟩, ?_,?_⟩
  · intro i
    exact ⟨fun _ => ⟨D.starRoot i,mem_univ _,(contains_iff hp _ _).mp (hv i)⟩,
      fun _ => mem_univ _⟩
  intro f _ g hg
  clear hg
  induction checked_joined ht hp he htet f g with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih ⟨mem_univ _,h.difference ht⟩

theorem checked_connected (ht : Tetra p V) (hp : Recorded p F) (h2 : TwoSided p)
    (he : ∀ e, edgeOk G F e = true) (htet : ∀ t, tetraOk G C D F t = true) :
    Connected p := by
  intro f g
  induction checked_joined ht hp he htet f g with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (adj_of_panel ht h2 h)

end TensorFrontiers.TR10.Cubic.Normalize.Sparse
