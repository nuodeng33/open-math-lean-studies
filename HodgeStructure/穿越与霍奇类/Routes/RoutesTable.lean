import RoutesZero

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {c v : ℤ} {l : ℕ} {z : Row V}

theorem schedule (M : Room V) (lt : j < a) (hh : h = (j+1)/2) :
    ∃ x, single M a j h x ∧ ∀ e, h ≤ e → e ≤ a+j-h →
      ∃ y, second M a j e x y ∧ period M a j y e ∧
      Walk M a j (start M) y 2
        (weight (f (a+h)) + weight (f (max j e)))
        (weight (f (a+h)) * weight (f (max j e))) := by
  obtain ⟨x,g,w⟩ := shared M lt hh
  refine ⟨x,g,?_⟩
  intro e lo hi
  obtain ⟨y,q⟩ := w e lo hi
  exact ⟨y,q,q.2.1,two_runs g q⟩

theorem any_iff (M : Room V) (lt : j < a) (pos : 1 ≤ j) :
    (∃ x l c v, Walk M a j (start M) x l c v ∧ period M a j x e) ↔
    (j+1)/2 ≤ e ∧ e ≤ a+j-(j+1)/2 := by
  constructor
  · rintro ⟨x,l,c,v,w,g⟩
    exact limits lt pos g w
  · rintro ⟨lo,hi⟩
    obtain ⟨_,_,r⟩ := schedule M lt rfl
    obtain ⟨y,_,q,w⟩ := r e lo hi
    exact ⟨y,_,_,_,w,q⟩

theorem forced (lt : j < a) (pos : 1 ≤ j) (h : j < e) (ne : e ≠ a)
    (w : Walk M a j (start M) x l c v) (g : period M a j x e) : 2 ≤ l := by
  match l with
  | 0 => exact (ne (idle g w)).elim
  | 1 => exact (Nat.not_le.mpr h (one_opt lt pos g w).1).elim
  | _ + 2 => omega

end Routes
