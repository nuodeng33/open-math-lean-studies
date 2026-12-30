import TridentBasis
namespace Cross

inductive Probe where
  | rr | lr | rl | hh | hhf

open Probe

def testL : Probe → Row
  | rr => ⟨0,0,0⟩
  | lr => ⟨0,0,1⟩
  | _ => ⟨0,1,0⟩

def testR : Probe → Row
  | rr => ⟨0,0,0⟩
  | rl => ⟨0,0,1⟩
  | _ => ⟨0,1,0⟩

def testZ : Probe → Star
  | rr | hh => ⟨0,1⟩
  | hhf => ⟨1,0⟩
  | _ => ⟨0,0⟩

def readings : Series Probe := ⟨testL,testR,testZ⟩

def testD : Probe → ℚ
  | rr => 1
  | _ => 0

def testH (d : ℤ) : Probe → ℚ
  | hh => 1
  | hhf => d
  | _ => 0

def observed (s d : ℤ) (v : Coef) : Probe → ℚ :=
  target s d readings v testD (testH d)

def projected (s d : ℤ) (v : Coef) : Probe → ℚ
  | rr => v.a
  | lr => s*v.b
  | rl => s*v.c
  | hh => v.e
  | hhf => v.b+v.c+d*v.e

theorem probe_agree (s d : ℤ) (v : Coef) :
    observed s d v = projected s d v := by
  funext i
  cases i <;>
    simp [observed, projected,target, readings, testD,testL,testR,testH,testZ,
      leftT,rightT,phi,divH] <;> ring

theorem by_observation (s d : ℤ) (v : Coef) :
    (∀ i, integ (observed s d v i)) ↔ tests s d v := by
  rw [probe_agree]
  constructor
  · intro h
    exact ⟨h rr,h lr,h rl,h hh,h hhf⟩
  · rintro ⟨a,b,c,e,f⟩ i
    cases i
    · exact a
    · exact b
    · exact c
    · exact e
    · exact f

end Cross
