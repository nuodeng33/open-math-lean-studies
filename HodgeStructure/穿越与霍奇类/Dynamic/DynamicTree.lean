import DynamicStart
open Finset Filter OrderWindow
open scoped Topology Classical
noncomputable section
namespace ScalarDecision

variable {s n : ℕ} {T : Finset ℕ}

/-- Well-founded deterministic trees. The next order may be any function
of the real answer. Query i means the positive power i+1. -/
inductive Tree where
  | finish (value : ℝ)
  | ask (i : ℕ) (next : ℝ → Tree)

abbrev Stream := ℕ → ℝ

def Tree.reply (u : Stream) : Tree → ℝ
  | .finish y => y
  | .ask i h => (h (u i)).reply u

def Tree.steps (u : Stream) : Tree → ℕ
  | .finish _ => 0
  | .ask i h => (h (u i)).steps u + 1

def Tree.path (u : Stream) : Tree → Finset ℕ
  | .finish _ => ∅
  | .ask i h => insert (i+1) ((h (u i)).path u)

theorem path_size (p : Tree) (u : Stream) : (p.path u).card ≤ p.steps u := by
  induction p with
  | finish _ => simp [Tree.path,Tree.steps]
  | ask i h ih =>
    rw [Tree.path,Tree.steps]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)

theorem path_pos (p : Tree) (u : Stream) : ∀ k ∈ p.path u, 0 < k := by
  induction p with
  | finish _ => simp [Tree.path]
  | ask i h ih =>
    intro k hk
    rw [Tree.path] at hk
    rcases mem_insert.mp hk with rfl|hh
    · exact Nat.succ_pos _
    exact ih _ k hh

/-- Only agreement at the points on the actual path is required. -/
theorem path_reply (p : Tree) (u v : Stream)
    (h : ∀ k ∈ p.path u, v (k-1) = u (k-1)) : p.reply v = p.reply u := by
  induction p with
  | finish _ => rfl
  | ask i g ih =>
    rw [Tree.path] at h
    have he : v i = u i := h (i+1) (mem_insert_self _ _)
    rw [Tree.reply,Tree.reply,he]
    exact ih _ (fun k hk => h k (mem_insert_of_mem hk))

def observed (u : Stream) (T : Finset ℕ) (i : T) : ℝ := u (i.val-1)

/-- Reading a fixed finite list is a special case of a tree. -/
theorem implement (T : Finset ℕ) (hp : ∀ k ∈ T, 0 < k) (f : (T → ℝ) → ℝ) :
    ∃ p : Tree, ∀ u : Stream, p.reply u = f (observed u T) ∧ p.steps u = T.card := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨.finish (f (fun _ => 0)),fun u => ⟨?_,rfl⟩⟩
    rw [Tree.reply]
    exact congrArg f (Subsingleton.elim _ _)
  | @insert a T ha ih =>
    let g := fun (x : ℝ) (y : T → ℝ) => f (fun i =>
      if h : i.val = a then x else y ⟨i.val, (mem_insert.mp i.property).resolve_left h⟩)
    choose p h using fun x => ih (fun k hk => hp k (mem_insert_of_mem hk)) (g x)
    refine ⟨.ask (a-1) p,fun u => ?_⟩
    rw [Tree.reply,Tree.steps,(h _ u).1,(h _ u).2,card_insert_of_notMem ha]
    refine ⟨congrArg f ?_,rfl⟩
    funext i
    split
    next hi => simp [observed,hi]
    rfl

end ScalarDecision
end
