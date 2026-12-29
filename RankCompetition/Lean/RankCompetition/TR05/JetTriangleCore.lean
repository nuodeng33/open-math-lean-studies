import RankCompetition.TR05.JetTriangleFrame
import RankCompetition.TR05.JetTriangle889
import RankCompetition.TR05.JetTwinTriples

/-!
The full dimension-bound hypothesis is needed only for the selected intermediate length.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Triangle

theorem single_exception (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hx : n B.x=8) (hy : n B.y=9) (hz : n B.z=8)
    (hu : r ≤ 25) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  have xy := B.xy
  have xz := B.xz
  have yz := B.yz
  let f : Fin 3 → Fin d := ![B.x.val,B.z.val,B.y.val]
  have hf : Function.Injective f := by
    intro a b he
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [f] at he; first | contradiction | (symm at he; contradiction))
  refine ⟨certified hd hn hr hg Radix.Mod8_8_9_25.rank ⟨f,hf⟩ ?_ hu,Pair.angular hd hn hr hg⟩
  intro i
  fin_cases i <;> simp [f,hx,hy,hz]

theorem triple (tab : Covered 2 240) (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three (univ : Finset (Fin d))) (hca : n B.z ≤ n B.x) (hab : n B.x < n B.y)
    (hw : n B.y+2 ≤ n B.x+n B.z) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  have hr' := (Nat.le_div_iff_mul_le (show 0 < (∑ j, (n j-1))+1 by omega)).mpr
    (show r*((∑ j, (n j-1))+1) ≤ ∏ j,n j by rw [add_comm]; exact ambient hd hn hr hg)
  rcases at_top p hn B (by omega) hca hab hw tab with ⟨I,U,b,hb,hs,_,hl,hf⟩ | ⟨hx,hy,hz⟩
  · rw [← hs] at hr' hl
    exact of_frame p hd hn hr hg hb hr' hl hf
  obtain ⟨hh,hf⟩ := MaxAxis.three_dims n B
  rw [hh,hf,hx,hy,hz] at hr'
  exact single_exception hd hn hr hg B hx hy hz hr'

theorem many (tab : Covered 2 240) (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hs : S.card=3) (hca : n B.z ≤ n B.x) (hab : n B.x < n B.y)
    (hm : ∀ i, n i ≤ n B.y) (hw : n B.y+2 ≤ n B.x+n B.z)
    (hc : 48 ≤ n B.z) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  rcases at_top p hn B (by omega) hca hab hw tab with h|h
  · obtain ⟨hh,hf⟩ := MaxAxis.three_dims n B
    refine of_large_core hd hn hr hg B.y hm (by omega) hs.ge (by omega) ?_ p
      (Twin.enlarge h (by unfold stock; split <;> omega))
    rw [hf,sq]
    have h₀ := Nat.mul_le_mul_left 24 (show n B.y ≤ 2*n B.x by omega)
    nlinarith only [Nat.mul_le_mul_right (n B.y) h₀,
      Nat.mul_le_mul_left (n B.x*n B.y) hc]
  omega

end Triangle

end RankCompetition.TR05.Jet
