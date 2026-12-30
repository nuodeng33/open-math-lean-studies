import RoutesRealized

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {u t i l d' : ℕ} {s : ℤ} {P : V}

def second (M : Room V) (a j e : ℕ) (x y : Row V) : Prop :=
  null M a j y ∧ period M a j y e ∧ apart M x y ∧
  pairing M a j x y = f (max j e)

theorem linked (m : fit j a e h t d i l)
    (hs : f (h+h-j) = 2*s+1) (M : Room V) :
    ∃ y, second M a j e ⟨f h,aim M s,0⟩ y := by
  obtain ⟨y,hq,hb⟩ := support m hs M
  exact ⟨_,final_null m hq,final_period m hb,final_apart _ _ _ _ _ _ _ _ _,
    (meeting m hb).trans (congrArg f m.order)⟩

theorem shared (M : Room V) (lt : j < a) (hh : h = (j+1)/2) :
    ∃ x, single M a j h x ∧
    ∀ e, h ≤ e → e ≤ a+j-h → ∃ y, second M a j e x y := by
  obtain ⟨s,hs⟩ := odd (h+h-j)
  obtain ⟨u,v⟩ := split_aim M s
  refine ⟨_,base (by omega) (by omega) (u.trans hs.symm) v,?_⟩
  intro e lo hi
  obtain ⟨_,_,_,_,m⟩ := index lt hh lo hi
  exact linked m hs M

end Routes
