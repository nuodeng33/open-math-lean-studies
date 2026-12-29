module

public import RankCompetition.TR05.JetAllocate

/-!
Round the actual rank once and retain both the row capacities and the bound on the number of ordinary centers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
variable {n h M r : ℕ}

/-- Number of complete rows before the last nonempty block. -/
def whole (r n : ℕ) := (r-1)/n

theorem split_count (hn : 0 < n) (hr : 2 ≤ r) :
    ∃ s, 0 < s ∧ s ≤ n ∧ r = s + whole r n*n := by
  refine ⟨(r-1)%n+1,by omega,Nat.mod_lt _ hn,?_⟩
  have he := Nat.mod_add_div (r-1) n
  rw [whole,mul_comm _ n]
  omega

theorem count_short (hn : 2 ≤ n) (hr : 2 ≤ r) : whole r n+1 < r := by
  obtain ⟨s,hs,_,he⟩ := split_count (by omega : 0 < n) hr
  have hh := Nat.mul_le_mul_left (whole r n) hn
  by_cases hz : whole r n = 0
  · omega
  omega

/-- Sufficient for every rank satisfying the dimension bound. -/
structure RoomForRows (n h M : ℕ) : Prop where
  rows : (h-1)*(n+(h-1))+1 ≤ M
  centers : h*(h+1)*(n+h) + M ≤ n*M

theorem last_count (hn : 0 < n) (hr : 2 ≤ r) :
    whole r n*n < r ∧ r ≤ (whole r n + 1)*n := by
  obtain ⟨s,hs,hs',he⟩ := split_count hn hr
  rw [Nat.succ_mul]
  omega

theorem RoomForRows.row (e : RoomForRows n h M) (hn : 0 < n) (hh : 0 < h) (hr : 2 ≤ r)
    (ha : r*(n+h) ≤ n*M) : r + (whole r n+1)*(h-1)+1 ≤ M := by
  obtain ⟨h₀,h₁⟩ := last_count hn hr
  by_cases hq : whole r n + 1 < h
  · have h' : whole r n + 1 ≤ h-1 := by omega
    have hd := Nat.mul_le_mul_right (n+(h-1)) h'
    rw [mul_add] at hd
    have := e.rows
    omega
  have hl : whole r n*h < M - r := by
    have hx := Nat.mul_lt_mul_of_pos_right h₀ hh
    rw [mul_comm _ n,mul_assoc] at hx
    have hu : n*(r + whole r n*h) < n*M := by
      rw [mul_add,mul_comm n r]
      exact (Nat.add_lt_add_left hx _).trans_le (by rwa [← mul_add])
    have := (Nat.mul_lt_mul_left hn).mp hu
    omega
  have hmul : (whole r n+1)*(h-1) + (whole r n+1) = whole r n*h + h := by
    rw [← Nat.mul_succ,show (h-1).succ=h by omega,Nat.succ_mul]
  omega

theorem RoomForRows.base (e : RoomForRows n h M) (hn : 0 < n) (hh : 0 < h) (hr : 2 ≤ r)
    (ha : r*(n+h) ≤ n*M) : (whole r n+h)*(h+1) < M := by
  have hs := (last_count hn hr).1
  have hb : whole r n*(n+h) < M := by
    apply (Nat.mul_lt_mul_left hn).mp
    rw [← mul_assoc,mul_comm n]
    exact (Nat.mul_lt_mul_of_pos_right hs (by omega : 0 < n+h)).trans_le ha
  apply (Nat.mul_lt_mul_right (by omega : 0 < n+h)).mp
  have hl := Nat.mul_lt_mul_of_pos_right hb (by omega : 0 < h+1)
  rw [add_mul,add_mul,mul_right_comm (whole r n)]
  have hc := e.centers
  nlinarith only [hl,hc]

end RankCompetition.TR05.Jet
