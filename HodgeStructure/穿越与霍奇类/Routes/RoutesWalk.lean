import RoutesCommon

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

def weight (v : ℤ) : ℤ := 2*v^2

def rank (M : Room V) (a j : ℕ) (x y : Row V) : ℤ :=
  weight (pairing M a j x y)

def step (M : Room V) (a j : ℕ) (x y : Row V) : Prop :=
  null M a j x ∧ null M a j y ∧ apart M x y ∧ pairing M a j x y ≠ 0

inductive Walk (M : Room V) (a j : ℕ) :
    Row V → Row V → ℕ → ℤ → ℤ → Prop where
  | endPt (x : Row V) (hx : null M a j x) (hy : primitive M x) :
      Walk M a j x x 0 0 1
  | more {x y z : Row V} {l : ℕ} {c d : ℤ} (s : step M a j x y)
      (w : Walk M a j y z l c d) :
      Walk M a j x z (l+1) (rank M a j x y+c) (rank M a j x y*d)

theorem separate (s : apart M x y) : primitive M y := by
  intro h
  have w := s 0 1 (by simpa using h.1) (by simpa using h.2.1)
    (fun z => by simpa using h.2.2 z)
  exact (by decide : ¬ (5:ℤ) ∣ 1) w.2

theorem birth (M : Room V) (a j : ℕ) : null M a j (start M) := by
  simp [start,null,M.q0]

theorem sign (d : ℕ) : weight (-f d) = weight (f d) := by
  simp [weight]

end Routes
