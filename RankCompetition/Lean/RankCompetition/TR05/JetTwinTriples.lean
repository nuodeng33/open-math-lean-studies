import RankCompetition.TR05.JetTwinUse
import RankCompetition.TR05.JetCircuitResult
import RankCompetition.TR05.JetTwinResult

/-!
Remove the large-size threshold completely for triples with two equal
largest dimensions. In higher orders apply the same proof whenever a
third dimension of at least 24 is available.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Twin

theorem full_triple {n : Fin 3 → ℕ} (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three (univ : Finset (Fin 3))) (he : n B.x = n B.y)
    (hz : ∀ j, n j ≤ n B.y) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases hu : n B.y ≤ 4
  · exact four_all (by decide) hn hr hg (fun i => (hz i).trans hu)
  rcases (hz B.z).eq_or_lt with h|h
  · apply equal_triple hn _ hr hg (a:=n B.y)
    intro i
    let t : ↥(univ : Finset (Fin 3)) := ⟨i,mem_univ _⟩
    have ht := mem_univ t
    rw [B.all,mem_insert,mem_insert,mem_singleton] at ht
    change n t.val=_
    rcases ht with hx|hy|hz'
    · rw [hx,he]
    · rw [hy]
    rw [hz',h]
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  obtain ⟨I,U,b,hb,hs,_,hl,hf⟩ := at_top p hn B he h.le (by omega) (by omega)
  apply of_frame p (by decide) hn hr hg hb _ (hs.symm ▸ hl) hf
  obtain ⟨hh,hh'⟩ := ordinary_bound hn B he
  have hv := ambient (by decide) hn hr hg
  rw [hh,hh'] at hv
  have := hn B.z
  rw [hs,Check.top]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n B.y+n B.y+n B.z-2)).mpr
  rw [show n B.y+n B.y+n B.z-2 = 1+(n B.y+n B.y+n B.z-3) by omega]
  exact hv

theorem substantial (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hs : S.card = 3) (he : n B.x=n B.y)
    (hz : ∀ j, n j ≤ n B.y) (ht : 24 ≤ n B.z) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  obtain ⟨hh,hf⟩ := ordinary_bound hn B he
  have hl := hz B.z
  have h := at_top p hn B he hl (by omega) (by omega)
  apply of_large_core hd hn hr hg B.y hz (by omega) hs.ge (by omega) _ p
  · rw [hh,hf,show n B.y+n B.y+n B.z-3+1=n B.y+n B.y+n B.z-2 by omega]
    exact enlarge h (by unfold budget;split <;> omega)
  rw [hf,sq,mul_comm 24]
  exact Nat.mul_le_mul_left _ ht

end Twin

theorem two_equal_largest_triple {n : Fin 3 → ℕ} (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (y z : Fin 3) (hyz : y ≠ z) (he : n y = n z) (hz : ∀ j, n j ≤ n z) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨S,B,hs,rfl,rfl,_⟩ := Twin.choose_axes n (by decide) y z hyz
  have hu : S=univ := eq_univ_of_card S (by simp [hs])
  subst S
  exact Twin.full_triple hn hr hg B he hz

end RankCompetition.TR05.Jet
