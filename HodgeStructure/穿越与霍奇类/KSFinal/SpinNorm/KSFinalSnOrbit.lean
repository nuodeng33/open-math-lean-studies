import KSFinalSnBlocks

namespace KSFinal
namespace SpinNorm

def aSign (i : Slot) := observed (unitAt i) 0
def bSign (i : Slot) := observed 0 (unitAt i)

def rAct (v : Bag) : Bag := ![-v 1,v 0,-v 3,v 2]
def jAct (v : Bag) : Bag := ![v 2,-v 3,v 0,-v 1]

theorem d4_action (v : Bag) :
    rAct (rAct v) = -v ∧ jAct (jAct v) = v ∧
      jAct (rAct (jAct v)) = -rAct v := by
  refine ⟨?_,?_,?_⟩ <;> funext k <;> fin_cases k <;> simp [rAct,jAct]

theorem a_orbits :
    rAct (aSign 0) = -aSign 2 ∧ rAct (aSign 2) = aSign 0 ∧
    rAct (aSign 1) = -aSign 3 ∧ rAct (aSign 3) = aSign 1 ∧
    jAct (aSign 0) = aSign 2 ∧ jAct (aSign 2) = aSign 0 ∧
    jAct (aSign 1) = -aSign 3 ∧ jAct (aSign 3) = -aSign 1 := by decide

theorem b_orbits :
    rAct (bSign 0) = bSign 3 ∧ rAct (bSign 3) = -bSign 0 ∧
    rAct (bSign 1) = bSign 2 ∧ rAct (bSign 2) = -bSign 1 ∧
    jAct (bSign 0) = -bSign 0 ∧ jAct (bSign 3) = bSign 3 ∧
    jAct (bSign 1) = bSign 1 ∧ jAct (bSign 2) = -bSign 2 := by decide

theorem pairs_cross :
    ∀ i j : Slot, i ≠ j →
      (bSign i = rAct (bSign j) ∨ bSign i = -rAct (bSign j)) →
      (aSign i ≠ rAct (aSign j) ∧ aSign i ≠ -rAct (aSign j)) := by decide

def overlap (a b : Bag) : ℤ :=
  a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3

theorem two_frames : ∀ i j : Slot,
    overlap (aSign i) (aSign j) = (if i = j then 4 else 0) ∧
    overlap (bSign i) (bSign j) = (if i = j then 4 else 0) ∧
    overlap (aSign i) (bSign j) = (if i = j then -2 else 2) := by decide

theorem four_cross {p q u v : Bag} (e : p + q + u + v = 0)
    (n : overlap p p = 4) (o : overlap p q = 0)
    (a : -2 ≤ overlap p u) (b : -2 ≤ overlap p v) :
    overlap p u = -2 ∧ overlap p v = -2 := by
  have h : overlap p p + overlap p q + overlap p u + overlap p v = 0 := by
    calc
      _ = overlap p (p+q+u+v) := by simp [overlap]; ring
      _ = 0 := by rw [e]; simp [overlap]
  omega

end SpinNorm
end KSFinal
