import PrefixWindow

namespace MF25.PrefixFreedom.Screen

private theorem short_same_sound {s t : Node} (h : same s t = true) : s = t := by
  rcases s with ⟨d,e,f,⟨a,b,c⟩,⟨x,y,z⟩⟩
  rcases t with ⟨d',e',f',⟨a',b',c'⟩,⟨x',y',z'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl

def TrimAccepted (m L h n : Nat) (xs : List Node) : Prop :=
  ∀ s ∈ xs, trimmed m L h n s = true

def trimCoverStep (m L h n : Nat) (s : Node) (kids : List Node) : Bool :=
  shortPhase m L h (m-(n+1)) s fun t =>
    if gateOK s t.one.head t.one.pivot && windowOK m L (m-n) t.loss (t.ds.headD 0)
    then present kids t else true

variable {m L h n : Nat} {s : Node} {xs : List Node}

theorem trimNil : TrimAccepted m L h n [] := by
  intro t ht
  contradiction

theorem trimCons (head : trimmed m L h n s = true) (tail : TrimAccepted m L h n xs) :
    TrimAccepted m L h n (s::xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact head
  exact tail t ht

theorem trimSplit (kids : List Node) (hn : 0 < n)
    (cover : trimCoverStep m L h n s kids = true)
    (ok : TrimAccepted m L h n kids) : trimmed m L h (n+1) s = true := by
  rw [trimmed]
  dsimp only
  split
  · rw [ite_eq_right (by simp;omega : ¬(n == 0) = true)]
    unfold trimCoverStep at cover
    refine short_mono m L h _ s _ _ ?_ cover
    intro t ht
    split
    next good =>
      by_cases hw : windowOK m L (m-n) t.loss (t.ds.headD 0) = true
      · rw [ite_eq_left (by rw [good,hw]; rfl)] at ht
        obtain ⟨u,hu,he⟩ := List.any_eq_true.mp ht
        exact short_same_sound he ▸ ok u hu
      · cases n with
        | zero => omega
        | succ n =>
          rw [trimmed]
          dsimp only
          rw [ite_eq_right hw]
    · rfl
  · rfl

end MF25.PrefixFreedom.Screen
