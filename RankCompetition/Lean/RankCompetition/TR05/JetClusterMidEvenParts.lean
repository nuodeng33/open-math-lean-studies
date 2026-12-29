module

public import RankCompetition.TR05.JetClusterMidEvenData

/-! Distribute longer blocks first, then shorter blocks, in cyclic order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven

variable {A q s k : ℕ}

def pieces (t : ℕ) (j : Fin k) := (t+(k-1-j.val))/k
def tip (j : Fin k) := if j.val+1=k then 1 else 0

theorem pieces_sum (hk : 2 ≤ k) (hl : k ≤ 4) (t : ℕ) :
    (∑ j : Fin k, pieces t j) = t := by
  rcases (show k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl <;>
    norm_num [Fin.sum_univ_succ,pieces] <;> omega

theorem tip_sum (hk : 2 ≤ k) (hl : k ≤ 4) : (∑ j : Fin k, tip j) = 1 := by
  rcases (show k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl <;> decide

theorem mixed (hk : 2 ≤ k) (hl : k ≤ 4) (hp : 2 ≤ k*s)
    (hm : 3*s+k*s ≤ A) (hs : s ≤ q)
    (m t z x : ℕ) (hn : 2 ≤ m) (hn' : m ≤ 4) (hz : z ≤ t) (hx : 2*x ≤ q)
    (h₀ : (t-z)*m+z*(m+1) = q)
    (h₁ : 2*q+A+s ≤ (t-z)*m^2+z*(m+1)^2+3)
    (hw : ∀ j : Fin k, (pieces t j-pieces z j)*m+pieces z j*(m+1)+tip j*3+2*x ≤ q ∧
      (pieces t j-pieces z j)*(m-1)^2+pieces z j*m^2+tip j*4+s ≤ q+x) :
    Nonempty (Supply A q s k) := by
  have he : (∑ j : Fin k, (pieces t j-pieces z j)) = t-z := by
    have he' (j : Fin k) : pieces t j-pieces z j + pieces z j = pieces t j :=
      Nat.sub_add_cancel (Nat.div_le_div_right (Nat.add_le_add_right hz _))
    have hu := sum_congr (s₁:=univ) rfl fun j _ => he' j
    rw [sum_add_distrib,pieces_sum hk hl,pieces_sum hk hl] at hu
    omega
  refine ⟨⟨m,fun j => pieces t j-pieces z j,pieces z,tip,x,0,0,hn,hn',hm,
    fun _ => hp,by omega,by rw [tip_sum hk hl,add_zero],?_,?_,hx,hw,by omega⟩⟩
  · rw [sum_add_distrib,← sum_mul,← sum_mul,he,pieces_sum hk hl,zero_mul,add_zero]
    exact h₀
  rw [sum_add_distrib,← sum_mul,← sum_mul,he,pieces_sum hk hl,zero_mul,add_zero]
  exact h₁

end RankCompetition.TR05.Jet.Cluster.MidEven
