import RankCompetition.TR05.JetTwin2666
import RankCompetition.TR05.JetTwinRoll
import RankCompetition.TR05.JetTwinTriples

/-!
Convert each terminal condition into the original two mean statements.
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

theorem use_reach (p : Entry n) (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (h : Reaches p univ r) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨_,_,hs,I,U,b,hb,rfl,_,hk,hf⟩ := h
  exact of_frame p hd hn hr hg hb hs hk hf

theorem small_mixed (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hx : n B.x=6) (hy : n B.y=6) (hz : n B.z=6)
    (hs : S.card=3) (hu : r ≤ 25) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Sᶜ.card by
    rw [card_compl,Fintype.card_fin,hs];omega)
  have hx' : j ≠ B.x.val := by rintro rfl;exact mem_compl.mp hj B.x.property
  have hy' : j ≠ B.y.val := by rintro rfl;exact mem_compl.mp hj B.y.property
  have hz' : j ≠ B.z.val := by rintro rfl;exact mem_compl.mp hj B.z.property
  have hxy := B.xy
  have hxz := B.xz
  have hyz := B.yz
  let f : Fin 4 → Fin d := ![j,B.x.val,B.y.val,B.z.val]
  have hf : Function.Injective f := by
    intro a b he
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [f] at he; first | contradiction | (symm at he; contradiction))
  refine ⟨certified (by omega) hn hr hg Radix.Mod2_6_6_6_25.rank ⟨f,hf⟩ ?_ hu,
    Pair.angular (by omega) hn hr hg⟩
  intro i
  have _ := hn j
  fin_cases i <;> simp [f,hx,hy,hz,hn j]

theorem transpose_cost (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (i : Fin d) (hi : ∀ j, n j ≤ n i)
    {s : ℕ} (hs : r ≤ s)
    (hc : (s + Test.upper s (n i) * (heightAt n i-1))*n i ≤ ∏ j, n j) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  apply largest hd hn hr hg i hi
  have hp := hn i
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<n i)
  rw [mul_comm (sizeAt _ _),sizeAt,mul_prod_erase _ _ (mem_univ _)]
  rw [← Test.roof_bound (hr.trans hs) (by omega : 0<n i)] at hc
  have hq : whole r (n i)+1 ≤ (s-1)/n i+1 :=
    Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right hs 1))
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add hs (Nat.mul_le_mul_right _ hq))).trans hc

end Twin

end RankCompetition.TR05.Jet
