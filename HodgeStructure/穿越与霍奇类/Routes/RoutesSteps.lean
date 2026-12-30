import RoutesWalk

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {c v : ℤ} {l : ℕ} {z : Row V}

theorem first_leg (b : single M a j e x) :
    step M a j (start M) x :=
  ⟨birth M a j,b.1,b.2.2.1,by rw [b.2.2.2]; exact neg_ne_zero.mpr (f_ne _)⟩

theorem first_run (b : single M a j e x) :
    Walk M a j (start M) x 1 (weight (f (a+e))) (weight (f (a+e))) := by
  have p := Walk.more (first_leg b) (Walk.endPt _ b.1 (separate b.2.2.1))
  simpa only [rank,b.2.2.2,sign,add_zero,mul_one] using p

theorem two_runs (b : single M a j h x) (q : second M a j e x y) :
    Walk M a j (start M) y 2
     (weight (f (a+h)) + weight (f (max j e)))
     (weight (f (a+h)) * weight (f (max j e))) := by
  have last : step M a j x y :=
     ⟨b.1,q.1,q.2.2.1,by rw [q.2.2.2]; exact f_ne _⟩
  have u := Walk.more (first_leg b) (Walk.more last (Walk.endPt _ q.1 (separate q.2.2.1)))
  simpa only [rank,b.2.2.2,q.2.2.2,sign,add_zero,mul_one] using u

theorem endpoint (w : Walk M a j x y l c v) :
    null M a j y ∧ primitive M y := by
  induction w with
  | endPt _ u p => exact ⟨u,p⟩
  | more _ _ ih => exact ih

end Routes
