import RoutesSpace

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

def null (M : Room V) (a j : ℕ) (x : Row V) : Prop :=
  f j * M.q x.n = x.z^2 + f a * x.z * x.k

def read (a : ℕ) (x : Row V) : ℤ := 2*x.z + f a*x.k

def pairing (M : Room V) (a j : ℕ) (x y : Row V) : ℤ :=
  f j * M.b x.n y.n - (x.z * read a y + f a * y.z * x.k)

def marks (M : Room V) (a j : ℕ) (x : Row V) (c : ℤ) : Prop :=
  c ∣ read a x ∧ c ∣ f a*x.z ∧ ∀ y, c ∣ f j * M.b x.n y

def period (M : Room V) (a j : ℕ) (x : Row V) (e : ℕ) : Prop :=
  ∀ c : ℤ, marks M a j x c ↔ c ∣ f e

def primitive (M : Room V) (x : Row V) : Prop :=
  ¬ (5 ∣ x.z ∧ 5 ∣ x.k ∧ ∀ y, (5:ℤ) ∣ M.b x.n y)

def start (M : Room V) : Row V := ⟨0,M.zero,1⟩

def apart (M : Room V) (x y : Row V) : Prop :=
  ∀ c d : ℤ, 5 ∣ c*x.z+d*y.z → 5 ∣ c*x.k+d*y.k →
    (∀ w, 5 ∣ c*M.b x.n w+d*M.b y.n w) → 5 ∣ c ∧ 5 ∣ d

end Routes
