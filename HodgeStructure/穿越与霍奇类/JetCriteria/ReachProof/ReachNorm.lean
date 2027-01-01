import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ReachNorm

def form (a b l s : ℤ) := (2*a-b)*l + (2*b-a)*s

theorem bytes (n : ℕ) :
    ∃ l s : ℕ, l ≤ n.sqrt ∧ s < 3*n.sqrt+2 ∧
      n = (3*n.sqrt+2)*l+s := by
  let k := n.sqrt
  let t := 3*k+2
  refine ⟨n/t,n%t,?_,Nat.mod_lt _ (by unfold t;omega),(Nat.div_add_mod _ _).symm⟩
  have h : n < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have ht : k+1 ≤ t := by unfold t;omega
  have := Nat.mul_le_mul_left (k+1) ht
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by unfold t;omega : 0<t)).mpr
    (lt_of_lt_of_le h this))

theorem adjust (δ : ℤ) :
    let k := δ.natAbs.sqrt
    ∃ l s : ℤ, l.natAbs ≤ k ∧ s.natAbs < 3*k+2 ∧
      form (2*k+1) k l s = δ := by
  let k := δ.natAbs.sqrt
  obtain ⟨l,s,hl,hs,hh⟩ := bytes δ.natAbs
  have hi : (δ.natAbs : ℤ) = (3*(k:ℤ)+2)*(l:ℤ)+(s:ℤ) := by
    have h := congrArg (fun z : ℕ => (z:ℤ)) hh
    simpa [k] using h
  dsimp only
  rcases le_total 0 δ with h|h
  · refine ⟨l,-s,?_,?_,?_⟩
    · omega
    · omega
    · rw [Int.natAbs_of_nonneg h] at hi
      unfold form
      unfold k at hi
      linarith only [hi]
  · refine ⟨-(l:ℤ),s,?_,?_,?_⟩
    · omega
    · omega
    · have en : (δ.natAbs : ℤ) = -δ := by omega
      rw [en] at hi
      unfold form
      unfold k at hi
      linarith only [hi]

end ReachNorm
