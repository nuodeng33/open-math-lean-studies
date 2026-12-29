import RankCompetition.TR05.JetEqual
import RankCompetition.TR05.JetPlaneCount
import RankCompetition.TR05.FourAll

/-!
Equal mode sizes in every order at least four, at all generically identifiable
ranks. The two conclusions refer to the same induced-volume Gaussian law.
-/

set_option autoImplicit false
noncomputable section
open Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane

variable {d r a : ℕ} {n : Fin d → ℕ}

theorem at_limit (p : Entry n) (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (he : ∀ i, n i = a) (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) (i : Fin d)
    (ho : Ordinary (chart p (univ.erase i)) (level d a))
    (hc : limit d a + level d a*((d-1)*(a-1)-1)+1 ≤ a^(d-1)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have h : r ≤ limit d a := by
    unfold limit
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 1+d*(a-1))).2
    simpa [he] using ambient hd hn hr hg
  have hb : whole r (n i)+1 ≤ level d a := by
    rw [he]
    exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right h 1))
  apply transpose_axis p hd hn hr hg i (ho.down hb)
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add h
    (Nat.mul_le_mul_right _ hb)) 1) ?_
  simpa [heightAt,sizeAt,he] using hc

theorem equal_sides (hd : 4 ≤ d) (hn : ∀ i, 2 ≤ n i) (he : ∀ i, n i = a)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases ha : a ≤ 4
  · exact four_all (by omega) hn hr hg (fun i => by rw [he];exact ha)
  by_cases hu : 35 ≤ a ∨ (5 ≤ d ∧ 8 ≤ a) ∨ 6 ≤ d
  · exact uniform_axis he hr hg (by omega)
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  let i : Fin d := ⟨0,by omega⟩
  apply at_limit p (by omega) hn he hr hg i
  · rcases (show d = 4 ∨ d = 5 by omega) with rfl | rfl
    · exact ordinary_three p he (by simp) (small_four (by omega) (by omega)).1
    exact ordinary_four p he (by simp) (by omega) (small_five (by omega) (by omega))
  rcases (show d = 4 ∨ d = 5 by omega) with rfl | rfl
  · exact (small_four (a:=a) (by omega) (by omega)).2
  exact (small_five (a:=a) (by omega) (by omega)).2.2.2

end RankCompetition.TR05.Jet
