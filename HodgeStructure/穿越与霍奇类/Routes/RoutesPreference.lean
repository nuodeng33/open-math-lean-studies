import RoutesTrade

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {c v : ℤ} {l : ℕ} {z : Row V}

def book (M : Room V) (a j e l : ℕ) (c v : ℤ) : Prop :=
  ∃ y, Walk M a j (start M) y l c v ∧ period M a j y e

theorem optimal (lt : j < a) (pos : 1 ≤ j) (lo : (j+1)/2 < e) (hi : e ≤ j)
    (r : book M a j e l c v) :
    let b := weight (f (a+e))
    let u := weight (f (a+(j+1)/2))
    let s := weight (f (max j e))
    u+s ≤ c ∧ b ≤ v ∧ (c = u+s → l = 2) ∧ (v = b → l = 1) := by
  dsimp only
  obtain ⟨y,w,g⟩ := r
  obtain ⟨p,k⟩ := strict lt lo hi
  match l with
  | 0 => have z := idle g w; omega
  | 1 =>
    obtain ⟨_,h,h'⟩ := one_opt lt pos g w
    omega
  | l+2 =>
    obtain ⟨h,h',further⟩ := two_opt lt g w
    by_cases t : 0 < l
    · have q := (further t).1
      omega
    · omega

end Routes
