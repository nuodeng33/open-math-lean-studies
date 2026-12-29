module

public import RankCompetition.TR05.JetCircuitZero
public import RankCompetition.TR05.JetCircuitOne
import Mathlib.Tactic.Linarith

/-! Equal three-way allocations. In the class 3q+2 no packet splits. -/

@[expose] public section
set_option autoImplicit false
open Finset
namespace RankCompetition.TR05.Jet.Circuit

namespace EqualRows

theorem two {n q s r : ℕ} (hq : 1 ≤ q) (hn : n = 3*q+2) (hr : r = n*q+s)
    (hp : 0 < s) (hs : s < n) : Scheduled n n n r := by
  have hd : 1 < n := by omega
  let L := routes n q s 1 1 hd hd (fun _ => false) false
  have hm (i : Fin n) : ¬L.marked i := by simp [L,route_mark]
  have hw (i : Fin n) : L.size i = if i.val < s then q+1 else q :=
    route_size (by omega) i
  have hc := two_caps hq hn hr hs.le
  refine ⟨Fin n, inferInstance,L,Fintype.card_fin _,?_⟩
  constructor
  · intro i
    simp [L,routes]
    split <;> omega
  · intro i
    simp [L,routes]
  · rw [hr]
    exact count hs.le _ hw
  · have hnr : n < r := by nlinarith
    simpa [L,routes] using hnr
  · exact rotate_ne hd (by omega)
  · intro i hi
    exact (hm i hi).elim
  · intro i _ hi
    exact (hm i hi).elim
  · exact route_width (by omega) (by omega)
  · intro i
    dsimp only
    have hi : L.primary i ≤ q^2 := by
      simp [L,routes,Layout.primary]
      split
      · simp
      · simpa only [sq] using Nat.mul_self_le_mul_self (Nat.sub_le q 1)
    rw [hw]
    split <;> omega
  · intro _ k hk
    exact (hm k hk).elim

end EqualRows

/-- A full layout at the integer dimension bound for equal sizes
starting at five, except six. The size-nine layout uses the bypass. -/
theorem scheduled_equal {n : ℕ} (hn : 5 ≤ n) (hne : n ≠ 6) :
    Scheduled n n n (n^3 / (3*n-2)) := by
  have h := Nat.mod_add_div n 3
  have hlt := Nat.mod_lt n (by decide : 0 < 3)
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
  · by_cases hnine : n = 9
    · subst n
      exact EqualRows.zero (q := 3) (s := 2) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hq : 4 ≤ n/3 := by omega
    obtain ⟨s,hr,hp,hs⟩ := EqualRows.zeroBounds hq
    have he : n = 3*(n/3) := by omega
    rw [he]
    exact EqualRows.zero (by omega) rfl hr hp (Or.inl hs)
  · have hq : 2 ≤ n/3 := by omega
    obtain ⟨s,hr,hp,hs⟩ := EqualRows.oneBounds hq
    have he : n = 3*(n/3)+1 := by omega
    rw [he]
    exact EqualRows.one hq rfl hr hp hs
  · have hq : 1 ≤ n/3 := by omega
    obtain ⟨s,hr,hp,hs⟩ := EqualRows.twoBounds hq
    have he : n = 3*(n/3)+2 := by omega
    rw [he]
    exact EqualRows.two hq rfl hr hp hs

end RankCompetition.TR05.Jet.Circuit
