import RankCompetition.TR05.JetResult
import RankCompetition.TR05.JetThreshold

/-!
Numerical applications of the transposed construction. All ranks in
these formats are treated under the original identifiability hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Finset NLA.Statements.TR06 NLA.TR06.Segre
open scoped Classical

namespace RankCompetition.TR05.Jet

variable {d r a : ℕ} {n : Fin d → ℕ}

theorem uniform_axis (hn : ∀ i, n i = a) (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (h : (4 ≤ d ∧ 35 ≤ a) ∨ (5 ≤ d ∧ 8 ≤ a) ∨ (6 ≤ d ∧ 5 ≤ a) ∨
      (7 ≤ d ∧ 4 ≤ a) ∨ (8 ≤ d ∧ 3 ≤ a)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have hd : 3 ≤ d := by omega
  have hmin (i : Fin d) : 2 ≤ n i := by rw [hn];omega
  let i : Fin d := ⟨0,by omega⟩
  by_cases he : d = 5 ∧ a = 8
  · obtain ⟨rfl,rfl⟩ := he
    have ha := ambient hd hmin hr hg
    simp [hn] at ha
    apply count_axis hd hmin hr hg i
    · simp [whole,heightAt,sizeAt,hn];omega
    simp [whole,heightAt,sizeAt,hn];omega
  apply all_axis hd hmin hr hg i
  suffices RoomForRows a ((d-1)*(a-1)) (a^(d-1)) by simpa [heightAt,sizeAt,hn]
  by_cases hh : 6 ≤ d ∧ 5 ≤ a
  · exact equal_6 hh.2 (by omega)
  rcases h with h|h|h|h|h
  · exact equal_4 h.2 (by omega)
  · exact equal_5 (by omega) (by omega)
  · exact equal_6 h.2 (by omega)
  · exact equal_7 h.2 (by omega)
  exact equal_8 h.2 (by omega)

end RankCompetition.TR05.Jet
