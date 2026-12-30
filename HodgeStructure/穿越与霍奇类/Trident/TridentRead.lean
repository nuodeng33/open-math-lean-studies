import TridentMark
namespace Cross

-- Source vector and its R-pairing with the test vector in the last slot.
structure Row where
  a : ℤ
  b : ℤ
  q : ℤ

structure Star where
  c : ℤ
  f : ℤ

def divH (s d : ℤ) (x : Row) : ℤ := x.a*s^2*d+x.b

def phi (s : ℤ) (x : Row) (z : Star) : ℤ :=
  x.b*z.c+s^2*x.a*z.f+s*x.q

def low (s d : ℤ) (j : Bool) (x : Row) :=
  (iso s d j ⟨0,0,x.a,x.b⟩).r

def mix (s d : ℤ) (j : Bool) (x : Row) (z : Star) : ℤ :=
  let o := iso s d j ⟨0,0,x.a,x.b⟩
  o.a*z.f+o.b*z.c+x.q

theorem low_read (s d : ℤ) (j : Bool) (x : Row) :
    low s d j x = -divH s d x := by
  unfold low divH
  rw [iso_input]

theorem mix_read (s d : ℤ) (j : Bool) (x : Row) (z : Star) :
    s * mix s d j x z - low s d j x * z.c = phi s x z := by
  rw [low_read]
  unfold mix divH phi
  rw [iso_input]
  dsimp
  ring

end Cross
