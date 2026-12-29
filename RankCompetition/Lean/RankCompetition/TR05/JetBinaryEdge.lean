import RankCompetition.TR05.JetBinaryEdgeStep
import RankCompetition.TR05.JetResult

/-!
Remove one of the two smaller nonbinary axes. At the first edge with a
binary factor the ordinary complement and the marked row both fit.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet

variable {d r : ℕ} {n : Fin d → ℕ}

theorem binary_edge (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (x y z w : Fin d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hall : ∀ i, i=x ∨ i=y ∨ i=z ∨ i=w)
    (h₂ : n w = 2) (he : n z+1 = n x+n y) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have hzy : z ≠ y := Ne.symm hyz
  have ht : univ.erase x = {z,y,w} := by
    ext i
    simp only [mem_erase,mem_univ,and_true,mem_insert,mem_singleton]
    constructor
    · intro hi
      rcases hall i with h | h | h | h
      · exact False.elim (hi h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (rfl | rfl | rfl)
      · exact Ne.symm hxz
      · exact Ne.symm hxy
      · exact Ne.symm hxw
  have hd : 3 ≤ d := by
    have hc := card_le_univ ({z,y,w} : Finset (Fin d))
    simpa [hzy,hzw,hyw] using hc
  have hh : heightAt n x = n z-1+(n y-1)+(2-1) := by
    simp [heightAt,ht,hzy,hzw,hyw,h₂,add_assoc]
  have hm : sizeAt n x = n z*(n y*2) := by
    simp [sizeAt,ht,hzy,hzw,hyw,h₂]
  have ha := (count_at hd hn hr hg x).2
  rw [hh,hm] at ha
  obtain ⟨hw,hc⟩ := BinaryEdge.room (hn x) (hn y) hr he ha
  let p : Entry n := fun i => ⟨0,by have := hn i; omega⟩
  refine transpose_axis p hd hn hr hg x ?_ ?_
  · rw [ht]
    have hle : n y ≤ n z := by have := hn x; omega
    exact (BinaryEdge.ordinary p y z w hyz hyw hzw (hn y) h₂ hle).down hw
  · rwa [hh,hm]

end RankCompetition.TR05.Jet
