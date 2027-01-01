import AbFamily

namespace ArrowBudget

def wedge (d : ℤ) := 10*d*d-10*d+2
def half (d : ℤ) := d*(4*d-3)
def twos (d : ℤ) := 2*wedge d+skip d-half d
def pairs (d : ℤ) := d*(2*d-1)
def critical (d : ℤ) := twos d + rank d

theorem half_zero (d : ℤ) :
    (twos d + pairs d) = 2*(wedge d + (d-1)/2 - d*(d-1)) := by
  unfold twos half pairs skip
  ring

theorem plus_zero (d : ℤ) : 2*d+2*pairs d = 4*(d*d) := by
  unfold pairs
  ring

theorem weighted_count {L : Table} {d : ℤ}
    (g : groups d L) :
    2*twos d + mass L (tag up) + 3*mass L (tag down) =
      4*(wedge d + (d-1)/2 - d*(d-1) + mass L (tag up) + 2*d - d*d) := by
  obtain ⟨a,b,_⟩ := g
  have h := two d
  have h1 := half_zero d
  have h2 := plus_zero d
  omega

theorem root_count {L : Table} {d : ℤ}
    (g : groups d L) :
    twos d + mass L (tag up) + mass L (tag down) = critical d := by
  obtain ⟨a,b,_⟩ := g
  unfold critical
  have h := (arithmetic d).2.1
  omega

end ArrowBudget
