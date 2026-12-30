import ArcadeSix

namespace AbelSurface
variable {R : Type*} [Ring R] (e : ℕ → R)

def sixStart (i : Bool) := if i then e 3*e 4 else e 1*e 2
def sixEnd (i : Bool) :=
  if i then (e 5+e 9)*(e 6+e 10) else (e 7+e 11)*(e 8+e 12)

def pulledSix (i : Bool) : R :=
  sixStart e i * (e 5*e 7) * (e 9*e 12) *
    ((e 2+e 6)*(e 3+e 7)) * ((e 2+e 10)*(e 4+e 12)) * sixEnd e i

theorem pull_six (h : Law e) (i : Bool) :
    pulledSix e i = if i then 0 else top e := by
  have t := expand_six e h i
  unfold sixD sixE at t
  cases i <;> simp only [sixA,sixB,sixC,sixF,expand_times] at t <;>
    simpa [pulledSix,sixStart,sixEnd,expand,letters,word] using t

theorem test_both (h : Law e) (d : ℤ) :
    pull e d d = (-d) • top e ∧
    pulledSix e false = top e ∧ pulledSix e true = 0 ∧
    pulledSix e false - pulledSix e true = top e := by
  refine ⟨pull_value e d d h, pull_six e h false, pull_six e h true, ?_⟩
  rw [pull_six e h,pull_six e h]
  simp

end AbelSurface
