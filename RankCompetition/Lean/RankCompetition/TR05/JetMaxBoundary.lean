module

public import RankCompetition.TR05.JetMaxShift
public import RankCompetition.TR05.JetMaxMargin

/-!
The shifted placement proves the last admissible row load at equality.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace MaxAxis
open Plane
variable {d N r m : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable {s f h M : ℕ}

theorem at_capacity (hs : s+2 ≤ N) (hf : f+1 ≤ h-1)
    (a : Fin N) : rowCost (stagger (f:=f) hs) h a ≤ s+(f+1)*N+(f+2)*(h-1) := by
  rw [rowCost,length_sum (by omega)]
  by_cases hm : (fiber (stagger (f:=f) hs).home a).Nonempty
  · obtain ⟨ha,hb⟩ := vacancy hs a hm
    have := Nat.mul_le_mul_right (h-1) ha
    rw [Nat.succ_mul (f+1)]
    omega
  have hx := card_le_univ (participants (stagger (f:=f) hs) a)
  rw [Fintype.card_option,Fintype.card_option,Fintype.card_fin] at hx
  rw [not_nonempty_iff_eq_empty.mp hm,card_empty,add_zero]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (h-1) hx) _

theorem complement_bound (hN : 5 ≤ N) (hr : 2 ≤ r) (ha : r*(N+h) ≤ N*M) :
    (whole r N+1-1)*(N+h) < M := by
  have he := (last_count (by omega : 0 < N) hr).1
  rw [Nat.add_sub_cancel]
  apply Nat.lt_of_mul_lt_mul_left (a:=N)
  rw [← mul_assoc,mul_comm N]
  exact (Nat.mul_lt_mul_of_pos_right he (by omega : 0 < N+h)).trans_le ha

theorem boundary (p : Full n) {i : Fin d} (hi : i ∉ S)
    (hN : 5 ≤ n i) (hh : 0 < ∑ j ∈ S, (n j-1)) (hr : n i < r)
    (ha : r*(n i + ∑ j ∈ S, (n j-1)) ≤ n i * ∏ j ∈ S, n j)
    (he : r + (whole r (n i)+1)*((∑ j ∈ S, (n j-1))-1) = ∏ j ∈ S, n j)
    (hu : FitsAt p S (n i) 1) :
    ∃ f s, (∀ j : Option (Option (Fin f)), 0 < lengths (n i) s j) ∧
      (∑ j : Option (Option (Fin f)), lengths (n i) s j) = r ∧
      f+2 = whole r (n i)+1 ∧ FullFrame (chart p (insert i S)) (lengths (f:=f) (n i) s) := by
  obtain ⟨s,hs,hs',hb⟩ := split_count (by omega : 0 < n i) (by omega : 2 ≤ r)
  obtain ⟨h₁,h₂,h₃⟩ := last_margin hN hh hr ha he hu.buffer hs hs' hb
  obtain ⟨f,hf⟩ : ∃ f, whole r (n i) = f+1 := ⟨whole r (n i)-1,by omega⟩
  refine ⟨f,s,?_,?_,by omega,?_⟩
  · rintro (_|(_|j)) <;> simp [lengths] <;> omega
  · rw [length_sum (by omega),← hf,← hb]
  apply add_by_placement p hi (stagger h₃) hh
  · intro a
    have ho := hu.ordinary (whole r (n i)+1) (Nat.succ_pos _) (complement_bound hN (by omega) ha)
    refine ho.down ((card_le_univ _).trans ?_)
    rw [Fintype.card_option,Fintype.card_option,Fintype.card_fin,hf]
  intro a
  refine (at_capacity h₃ (hf ▸ h₂) a).trans ?_
  rw [← he,hf]
  rw [hf] at hb
  rw [← hb]

end MaxAxis

end RankCompetition.TR05.Jet
