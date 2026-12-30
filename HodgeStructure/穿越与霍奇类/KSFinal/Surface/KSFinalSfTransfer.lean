import KSFinalSfBuild

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {S T : Word} {p q : Counts a} {n m : ℕ}

theorem opp_live {x : Letter} (hx : live a x) : live a (opposite x) := by
  cases x <;> exact hx

theorem Build.live_all (h : Build a S n) : ∀ x∈S, live a x := by
  induction h with
  | nil => simp
  | duo hx =>
    intro x h
    simp only [pair,atom,Multiset.mem_add,Multiset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact hx
    exact opp_live hx
  | face hl _ _ => exact hl
  | add _ _ h1 h2 =>
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (h1 x) (h2 x)
  | erase _ _ ih => exact fun x hx => ih x (Multiset.mem_add.mpr (.inl hx))

theorem pad_build (h : Pad a S) : Build a S 0 := by
  induction h with
  | nil => exact .nil
  | duo hx => exact .duo hx
  | add _ _ hs ht => exact .add hs ht

theorem pad_remove (h : Pad a T) (g : Build a (S+T) n) : Build a S n := by
  induction h generalizing S with
  | nil => rwa [add_zero] at g
  | duo hx => exact .erase hx g
  | add _ _ h1 h2 =>
    rw [← add_assoc] at g
    exact h1 (h2 g)

theorem transfer (h : Compatible a S T) (g : Build a T n) : Build a S n := by
  obtain ⟨A,B,hA,hB,e⟩ := h
  apply pad_remove hA
  rw [e]
  exact g.add (pad_build hB)

theorem same_signal (hl : ∀ x∈S, live a x) (h : Makes a S) (g : Build a T n)
    (he : signal a T=signal a S) : Build a S n := by
  have hs := (canonical hl h).plan
  have ht := (canonical g.live_all g.makes).plan
  have ep : positive a T=positive a S :=
    funext fun k => congrArg Int.toNat (congrFun he k)
  have en : negative a T=negative a S :=
    funext fun k => congrArg (fun z : ℤ => (-z).toNat) (congrFun he k)
  rw [ep,en] at ht
  exact transfer (Compatible.trans hs (Compatible.flip ht)) g

end Surface
end
end KSFinal
