import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext

namespace OrbitTable

@[ext] structure Quad (M : Type*) where
  a : M
  b : M
  c : M
  d : M

@[ext] structure Six (M : Type*) where
  ab : M
  ac : M
  ad : M
  bc : M
  bd : M
  cd : M

variable {M : Type*} [AddCommGroup M]

def incidence (q : Quad M) : Six M :=
  ⟨q.a+q.b,q.a+q.c,q.a+q.d,q.b+q.c,q.b+q.d,q.c+q.d⟩

def pull (s : Six M) : Quad M :=
  ⟨s.ab+s.ac+s.ad,s.ab+s.bc+s.bd,s.ac+s.bc+s.cd,s.ad+s.bd+s.cd⟩

def anti (s : Six M) : Six M :=
  ⟨s.ab-s.cd,s.ac-s.bd,s.ad-s.bc,s.bc-s.ad,s.bd-s.ac,s.cd-s.ab⟩

def twice (s : Six M) : Six M :=
  ⟨s.ab+s.ab,s.ac+s.ac,s.ad+s.ad,s.bc+s.bc,s.bd+s.bd,s.cd+s.cd⟩

def total (q : Quad M) : M := q.a+q.b+q.c+q.d

def delta (q : Quad M) : Quad M :=
  ⟨q.a+q.a+q.a+q.a-total q,q.b+q.b+q.b+q.b-total q,
   q.c+q.c+q.c+q.c-total q,q.d+q.d+q.d+q.d-total q⟩

theorem four (q : Quad M) :
    pull (anti (incidence q)) = delta q := by
  ext <;> simp only [pull, anti, incidence, delta, total] <;> abel

theorem six (s : Six M) :
    anti (incidence (pull (anti s))) = twice (twice (anti s)) := by
  ext <;> simp only [pull, anti, incidence, twice] <;> abel

theorem back (s : Six M) :
    total (pull (anti s)) = 0 := by
  simp only [pull,anti,total]; abel

theorem allTerms (q : Quad M) (s : Six M) :
    pull (anti (incidence q)) = delta q ∧
    anti (incidence (pull (anti s))) = twice (twice (anti s)) ∧
    total (pull (anti s)) = 0 := ⟨four q,six s,back s⟩

end OrbitTable