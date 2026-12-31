import QuadraticBridge

namespace Sheets

def x24 (k : ℕ) := k%24 + (5*k)%24 + (3*k)%24 + (15*k)%24
def u24 (k : ℕ) := k%24 + (5*k)%24 + (18*k)%24
def v24 (k : ℕ) := (3*k)%24 + (15*k)%24 + (6*k)%24
def rest24 (k : ℕ) := k%24 + (5*k)%24 + (7*k)%24 + (11*k)%24

theorem deck :
    (5*5)%24=1 ∧ (5*3)%24=15 ∧ (5*15)%24=3 ∧
    (7*7)%24=1 ∧ (7*3)%24 + 3 = 24 ∧ (7*15)%24 + 15 = 24 ∧
    (7*5)%24=11 ∧ (5*18)%24=18 ∧ (5*6)%24=6 := by decide +kernel

theorem all24 (k : Fin 24) (hk : k.val.Coprime 24) :
    let i := k.val
    (x24 i = x24 (5*i) ∧ u24 i = u24 (5*i) ∧ v24 i = v24 (5*i)) ∧
    (u24 i = 24 ∧ rest24 i = 24 ∨ u24 i = 48 ∧ rest24 i = 72) ∧
    (v24 i = 24 ↔ i%4=1) ∧
    (3 - x24 i / 24 = (2-u24 i /24) + (2-v24 i /24)) ∧
    (3 - x24 (7*i) /24 + (2-v24 i /24) = 3-u24 i /24) ∧
    (3 - x24 i /24 = 1 ↔ 3 - x24 (7*i) /24 ≠ 1) ∧
    types (3-x24 i/24) (3-x24 (7*i)/24) (2-u24 i/24) = [0,2,2,0] := by
  revert hk k
  decide +kernel

theorem localThree :
    (1:ℕ)%8 ≠ 0 ∧ 5%8≠0 ∧ 3%8≠0 ∧ 15%8≠0 ∧
    (3^2-1)%8=0 ∧ 1%3=(-2:ℤ)%3 ∧
    (∀ n : Fin 3, n.val^2%3≠2) := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,modThree⟩

end Sheets
