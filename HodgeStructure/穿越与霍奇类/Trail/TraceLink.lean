import TraceArc

/-! A loop and an arbitrary path. At a private joint the first edge is
computed by replacing that coordinate by a new variable. -/
namespace TraceArc
open OddSlice Finset
variable {R I : Type*} [CommRing R] [Fintype I] {p : ℕ}

structure Arc (R I : Type*) [CommRing R] [Fintype I] (p : ℕ) where
  n : ℕ
  u : ℕ → I → R
  a : ℕ → R
  b : ℕ → R
  v : ℕ → R
  hp : p % 2 = 1
  hi : Fintype.card I + 2 = p
  he : ∀ i, i ≤ n → lowerOdd
      (append (append (u i) (a i*v i)) (b i*v (i+1))) p
  hs : ∀ i, i < n → b i ^ p + a (i+1) ^ p = 1

def energy (e : Arc R I p) := total (e.n+1) p e.u e.a e.b e.v

theorem boundary (e : Arc R I p) :
    energy e = (1-e.a 0 ^ p) * e.v 0 ^ p - e.b e.n ^ p * e.v (e.n+1) ^ p :=
  telescope e.n p e.hp e.hi e.u e.a e.b e.v e.he e.hs

theorem loop (e : Arc R I p) (h : e.v (e.n+1) = e.v 0) :
    energy e = (1-e.a 0 ^ p-e.b e.n ^ p) * e.v 0 ^ p :=
  closed e.n p e.hp e.hi e.u e.a e.b e.v e.he e.hs h

theorem two_outside (e : Arc R I p) (h : e.v (e.n+1) = e.v 0)
    (z w : R) (hs : (1-e.a 0 ^ p-e.b e.n ^ p) * e.v 0 ^ p + z^p + w^p = 0) :
    energy e + z^p + w^p = 0 := by
  rwa [loop e h]

theorem meet (e f : Arc R I p) (h : e.v (e.n+1) = e.v 0)
    (j : e.v 0 = f.v 0)
    (hs : (1-e.a 0 ^ p-e.b e.n ^ p-f.a 0 ^ p) * f.v 0 ^ p +
      (1-f.b f.n ^ p) * f.v (f.n+1)^p = 0) :
    energy e + (energy f - f.v 0 ^ p) + f.v (f.n+1)^p = 0 := by
  rw [loop e h, boundary f, j]
  convert hs using 1
  ring

theorem private_edge {J : Type*} [Fintype J]
    (p : ℕ) (u : J → R) (α κ ρ x z v t : R)
    (ht : α*ρ*κ = t) :
    edge p (append u (ρ*x)) α κ z v - (ρ*x)^p =
      (∑ i, u i ^ p) - p*t*x*z*v*∏ i, u i := by
  rw [edge, Fintype.sum_option, Fintype.prod_option, ← ht]
  simp only [append]
  ring

theorem corrected (e f : Arc R I p) (h : e.v (e.n+1) = e.v 0)
    (hc : e.a 0 ^ p + e.b e.n ^ p = 1) (r : R)
    (hs : (1-f.a 0 ^ p) * f.v 0 ^ p +
      (1-f.b f.n ^ p) * f.v (f.n+1)^p - r^p = 0) :
    energy e - r^p + energy f + f.v (f.n+1)^p = 0 := by
  rw [loop e h, boundary f, ← sub_add_eq_sub_sub, hc, sub_self, zero_mul]
  convert hs using 1
  ring

theorem private_joint {J : Type*} [Fintype J]
    (e f : Arc R I p) (h : e.v (e.n+1) = e.v 0)
    (hc : e.a 0 ^ p + e.b e.n ^ p = 1)
    (u : J → R) (ρ t rest : R) (ht : e.a 0*ρ*e.b 0 = t)
    (hn : energy e = edge p (append u (ρ*f.v 0)) (e.a 0) (e.b 0) (e.v 0) (e.v 1) + rest)
    (hs : (1-f.a 0 ^ p) * f.v 0 ^ p +
      (1-f.b f.n ^ p) * f.v (f.n+1)^p - (ρ*f.v 0)^p = 0) :
    ((∑ i, u i ^ p) - p*t*f.v 0*e.v 0*e.v 1*∏ i, u i) + rest +
      energy f + f.v (f.n+1)^p = 0 := by
  have h0 := corrected e f h hc _ hs
  rw [hn, add_sub_right_comm, private_edge _ _ _ _ _ _ _ _ _ ht] at h0
  exact h0

end TraceArc
