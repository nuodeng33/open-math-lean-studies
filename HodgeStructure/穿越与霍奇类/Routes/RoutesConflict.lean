import RoutesPreference

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {c v : ℤ} {l : ℕ} {z : Row V}

theorem conflict (M : Room V) (lt : j < a) (pos : 1 ≤ j)
    (lo : (j+1)/2 < e) (hi : e ≤ j) :
    let b := weight (f (a+e))
    let r := weight (f (a+(j+1)/2))
    let s := weight (f (max j e))
    book M a j e 1 b b ∧ book M a j e 2 (r+s) (r*s) ∧
    r+s < b ∧ b < r*s ∧ ∀ l c v, book M a j e l c v →
      r+s ≤ c ∧ b ≤ v ∧ (c = r+s → l = 2) ∧ (v = b → l = 1) := by
  dsimp only
  obtain ⟨x,hx⟩ := first_table M a lo.le hi
  obtain ⟨_,_,r⟩ := schedule M lt rfl
  obtain ⟨y,_,g,t⟩ := r e lo.le (by omega)
  obtain ⟨u,w⟩ := strict lt lo hi
  exact ⟨⟨x,first_run hx,hx.2.1⟩,⟨y,t,g⟩,u,w,fun _ _ _ => optimal lt pos lo hi⟩

end Routes
