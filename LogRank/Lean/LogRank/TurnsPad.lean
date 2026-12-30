module

public import LogRank.TurnsSwitch

/-! A tree with at most k speaker changes gives k alternating messages.
A run of bits from the same party fits into a single depth-sized message.
The last run is evaluated locally by the decoder. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Turns
open LogRankConjecture

variable {X Y : Type} {d k : ℕ} {P : Protocol X Y}

private theorem local_answer (hc : changes false P ≤ 0) :
    ∃ out : X → Bool, ∀ x y, out x = P.eval x y := by
  induction P with
  | leaf b => exact ⟨fun _ => b,fun _ _ => rfl⟩
  | sendLeft p next ih =>
    simp only [changes,Bool.false_eq_true,ite_false,Nat.zero_add] at hc
    have h (i : Bool) : changes false (next i) ≤ 0 := by cases i <;> omega
    choose out he using fun i => ih i (h i)
    exact ⟨fun x => out (p x) x,fun x y => he (p x) x y⟩
  | sendRight p next _ =>
    simp only [changes,Bool.false_eq_true,ite_false] at hc
    omega

/-- The head budget can track the depth of the current subtree while all
later budgets stay fixed. This permits fusing another bit on the left. -/
private theorem pad_head
    (back : ∀ Q : Protocol Y X, changes false Q ≤ k → Q.depth ≤ d →
      Play (List.replicate k d) Q.eval)
    (hc : changes false P ≤ k+1) (hd : P.depth ≤ d) :
    Play (P.depth :: List.replicate k d) P.eval := by
  induction P with
  | leaf b => exact Play.const _ b
  | sendLeft p next ih =>
    let m := max (next false).depth (next true).depth
    simp only [changes,Bool.false_eq_true,ite_false,Nat.zero_add] at hc
    rw [Protocol.depth] at hd
    have h (i : Bool) : Play (m :: List.replicate k d) (next i).eval := by
      have h₁ : changes false (next i) ≤ k+1 := by cases i <;> omega
      have h₂ : (next i).depth ≤ m := by unfold m; cases i <;> omega
      exact (ih i h₁ (h₂.trans (by unfold m; omega))).widen h₂
    exact fuse (a := 1) (I := Bool) (by simp) p (fun i => (next i).eval) h (fun _ _ => rfl)
  | sendRight p next _ =>
    obtain ⟨Q,hQ,hdepth,hchange⟩ := flip (Protocol.sendRight p next)
    have ht : changes false Q ≤ k := by
      rw [hchange]
      simp only [changes,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,Nat.zero_add] at hc ⊢
      omega
    have hp := back Q ht (hdepth.trans_le hd)
    exact Play.send (fun _ => 0) (fun _ => Q.eval) (fun _ => hp) (fun x y => by rw [hQ])

theorem of_tree (hc : changes false P ≤ k) (hd : P.depth ≤ d) :
    Play (List.replicate k d) P.eval := by
  induction k generalizing X Y with
  | zero =>
    obtain ⟨out,he⟩ := local_answer hc
    exact Play.done out he
  | succ k ih =>
    rw [List.replicate_succ]
    exact (pad_head (fun Q hQ h => ih (P := Q) hQ h) hc hd).widen hd

theorem of_switches (hc : switches P ≤ k) (hd : P.depth ≤ d) :
    Play (List.replicate k d) P.eval ∨ Play (List.replicate k d) (Function.swap P.eval) := by
  rcases min_le_iff.mp hc with h|h
  · exact Or.inl (of_tree h hd)
  obtain ⟨Q,he,hdepth,hchange⟩ := flip P
  right
  rw [← he]
  exact of_tree ((hchange false).trans_le h) (hdepth.trans_le hd)

end LogRank.Turns
