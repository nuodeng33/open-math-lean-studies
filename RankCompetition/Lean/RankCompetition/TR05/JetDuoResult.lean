import RankCompetition.TR05.JetDuoRange
import RankCompetition.TR05.JetDuoWitness
import RankCompetition.TR05.JetBelow

/-!
Unequal three-way tensors. The integer test is made at the dimension bound
and works for every admissible rank, without requiring the top rank to be
identifiable. A coarser, division-free condition suffices in particular for
every fixed aspect ratio when the dimensions grow.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Circuit Plane

variable {d r m a : ℕ} {n : Fin d → ℕ}

/-- Any valid allocation on the three original axes suffices. -/
theorem of_allocation (hd : d = 3) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (T : Three (univ : Finset (Fin d))) (hab : n T.x ≤ n T.y)
    (hm : r ≤ m) (hs : Duo.Allocated (n T.x) (n T.y) (n T.z) m) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨I,U,L,hc,H⟩ := hs
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨f,hf⟩ := Duo.witness T p (hn T.x) hab e H
  refine below (by omega) hn hr hg H.pos_len (hm.trans_eq H.sum_len.symm) ?_ f ?_
  · rw [H.sum_len]
    exact H.few
  rwa [H.sum_len]

variable {v : Fin 3 → ℕ} (T : Three (univ : Finset (Fin 3)))

theorem comparable (hn : ∀ i, 2 ≤ v i) (hxy : v T.x ≤ v T.y) (hyz : v T.y ≤ v T.z)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable v r)
    (hw : let a := v T.x; let b := v T.y; let c := v T.z
          4*(a+b-2) ≤ (a*b*c/(a+b+c-2)/c-2)^2) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  let a := v T.x
  let b := v T.y
  let c := v T.z
  have ha : 2 ≤ a := hn T.x
  have hb : 2 ≤ b := hn T.y
  have hc : 2 ≤ c := hn T.z
  have hx : r*(a+b+c-2) ≤ a*b*c := by
    have h := ambient (by decide) hn hr hg
    rw [(MaxAxis.three_dims v T).1,(MaxAxis.three_dims v T).2] at h
    rw [show a+b+c-2 = 1+((a-1)+(b-1)+(c-1)) by omega]
    exact h
  have ht := (Nat.le_div_iff_mul_le (by omega : 0 < a+b+c-2)).mpr hx
  exact of_allocation rfl hn hr hg T hxy ht
    (Duo.automatic ha hxy hyz (Nat.div_mul_le_self _ _) hw).fill

theorem comparable_scale (hn : ∀ i, 2 ≤ v i) (hxy : v T.x ≤ v T.y) (hyz : v T.y ≤ v T.z)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable v r)
    (hw : 100*(v T.z)^2 ≤ (v T.x)^2*v T.y) :
    InfiniteMean v r ∧ FiniteAngularMean v r :=
  comparable T hn hxy hyz hr hg (Duo.range (hn T.x) hxy hyz hw)

end RankCompetition.TR05.Jet
