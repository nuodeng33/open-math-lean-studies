import HodgeWindowCycles

namespace HodgeWindow

variable {A : Type*} [AddCommGroup A] {P : Frame A}

variable (D : First P)

def second : Frame (cohom D) where
  wt i := (column D i).comap (cohom D).subtype
  L := shiftCoh D
  bound := P.bound
  low := by
    intro i x h hx
    exact Subtype.ext ((page D).low (i:=i) (x:=x.val) h hx)
  shift := by
    intro i x hx
    exact (page D).shift (i:=i) (x:=x.val) hx
  detect := by
    intro n x hx hz
    apply Subtype.ext
    apply (page D).detect n (x:=x.val) hx
    change (nextL D)^[n] x.val = 0
    rw [← shift_iter, hz]
    rfl
  cover := by
    intro n x hx
    obtain ⟨y,hy,he⟩ := (page D).cover n (x:=x.val) hx
    refine ⟨⟨y,col_ker D (i:=-(n:ℤ)) hy⟩,hy,Subtype.ext ?_⟩
    exact (shift_iter D n _).trans he

theorem second_kill (f : Lower (second D) (second D)) {i : ℤ}
    {x : cohom D} (h : x ∈ (second D).wt i) : f.f x = 0 :=
  kill f h

/-- Later differentials may be specified recursively only when every
preceding page differential has vanished. -/
theorem all_pages (f : ℕ → cohom D → cohom D)
    (stepData : ∀ j : ℕ,
      (∀ t < j, ∀ (i : ℤ) (x : cohom D), x ∈ (second D).wt i → f t x = 0) →
      ∃ F : Lower (second D) (second D), F.delta = j+1 ∧
        ∀ (i : ℤ) (x : cohom D), x ∈ (second D).wt i → F.f x = f j x)
    (j : ℕ) (i : ℤ) (x : cohom D) (hx : x ∈ (second D).wt i) : f j x = 0 := by
  induction j using Nat.strong_induction_on generalizing i x with
  | ind j ih =>
    obtain ⟨F,_,hf⟩ := stepData j ih
    exact (hf i x hx).symm.trans (second_kill D F hx)

end HodgeWindow
