import MarkedPrym.Threshold

namespace MarkedPrym

def choose : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,k+1 => choose n k + choose n (k+1)

def multiplicity (m r : Nat) := m^6 * choose (r-1) (r/2-1)

theorem first_packet :
    multiplicity 3 4 = 2187 ∧
    multiplicity 3 4 * 2 = 4374 ∧
    multiplicity 3 4 * 8 = 17496 := by decide +kernel

theorem dimensions (a d : Nat) (h : a = 3*d+4) :
    7*d+a = 2*(5*d+2) := by omega

theorem any_delay (D a b j : Nat) :
    (∃ t ≤ 2*j, active D 7 (3*D+4) a b t) ↔
      D ≤ a ∧ 1 ≤ b ∧ 5*D+2 ≤ j := by
  rw [threshold]
  have h := dimensions (3*D+4) D rfl
  omega

theorem equal_delay (m a b j : Nat) :
    (∃ t ≤ 2*j, active (2*m+1) (6*m+7) (6*m+7) a b t) ↔
      2*m+1 ≤ a ∧ 1 ≤ b ∧ (6*m+7)*(m+1) ≤ j := by
  rw [threshold]
  have h : (6*m+7)*(2*m+1)+(6*m+7)=2*((6*m+7)*(m+1)) := by grind
  omega

theorem same_dimension (a b j : Nat) :
    (∃ t ≤ 2*j, active 3 13 13 a b t) ↔
      3 ≤ a ∧ 1 ≤ b ∧ 26 ≤ j := equal_delay 1 a b j

theorem disjoint_positions (r : Nat) (hr : 4 ≤ r) (he : r%2=0) :
    r - 1 ≥ r/2 - 1 ∧ 2*((r+4)/2)=r+4 := by omega

theorem initial_signs (m : Nat) :
    (3*(2*m+1)+3)/2 + (3*(2*m+1)-3)/2 = 3*(2*m+1) ∧
    (3*(2*m+1)+3)/2 = (3*(2*m+1)-3)/2+3 := by omega

theorem deck_separates (d : Nat) : (3*d+4)%3=1 ∧ (2*(3*d+4))%3=2 := by omega

end MarkedPrym
