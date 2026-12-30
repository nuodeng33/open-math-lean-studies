import PivotFiveEnd

namespace Pivot

variable {R k : Type*} [CommRing R] [CommRing k]
variable {P : Supply R} {π : R →+* k}
variable {m l q : R}

structure Four (R : Type*) where
  x : R
  y : R
  ef : R
  c : R

def rowDiff (P : Supply R) (p q : Four R) : Prop :=
  P.hit (p.x-q.x) (p.y-q.y) (p.ef-q.ef) (p.c-q.c)

def row (m l q t e c : R) : Four R :=
  ⟨e, e*(5*(l*t-2*q)+(m*t-5*q)), e*e*(l*t-2*q), c⟩

def swap (p : Four R) : Four R := ⟨p.y,p.x,p.ef,p.c⟩

def table (P : Supply R) (m l q c : R) :=
  rowDiff P (row m l q 1 1 c) (row m l q 1 (-1) c) ∧
  rowDiff P (swap (row m l q 1 1 c)) (swap (row m l q 1 (-1) c)) ∧
  rowDiff P (row m l q 2 1 c) (row m l q 1 1 c)

theorem sign_rows {c : R} (h : m=5*l) (s : table P m l q c) :
    P.hit 2 (2*(2*m-15*q)) 0 0 ∧
    P.hit (2*(2*m-15*q)) 2 0 0 ∧
    P.hit 0 (2*m) l 0 := by
  obtain ⟨a,b,d⟩ := s
  simp only [rowDiff,swap,row,(orthogonal h q 1).2.2,(orthogonal h q 2).2.2] at a b d
  refine ⟨?_,?_,?_⟩
  · apply rewrite_hit a <;> ring
  · apply rewrite_hit b <;> ring
  · apply rewrite_hit d <;> ring

end Pivot
