import RoutesTwo

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {c v : ℤ} {l : ℕ} {z : Row V}

theorem initial (M : Room V) (a j : ℕ) : period M a j (start M) a := by
  intro c
  simp [marks,start,read,M.b0]

theorem unique {d : ℕ} (g : period M a j x d) (k : period M a j x e) : d = e := by
  exact le_antisymm (f_small ((k _).mp ((g _).mpr (dvd_refl _))))
    (f_small ((g _).mp ((k _).mpr (dvd_refl _))))

theorem idle (g : period M a j x e) (w : Walk M a j (start M) x 0 c v) :
    e = a := by
  cases w
  exact unique g (initial M a j)

theorem one_iff (M : Room V) (lt : j < a) (pos : 1 ≤ j) :
    (∃ x c v, Walk M a j (start M) x 1 c v ∧ period M a j x e) ↔
    (j+1)/2 ≤ e ∧ e ≤ j := by
  constructor
  · rintro ⟨x,c,v,w,k⟩
    exact ⟨(limits lt pos k w).1,(one_opt lt pos k w).1⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨x,q⟩ := first_table M a lo hi
    exact ⟨x,_,_,first_run q,q.2.1⟩

end Routes
