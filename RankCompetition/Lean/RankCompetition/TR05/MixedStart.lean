module

public import RankCompetition.TR05.MixedMany
public import RankCompetition.TR05.MixedChart

/-!
Simultaneous independent mixed pairs. Extra ordinary tangents
can be obtained by deleting the polar part of selected blocks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group.Mixed

open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Group.Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

open RankCompetition.TR05.Confluence

variable (p : Full n)

theorem all_mixed {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
    (e : P ⊕ Y ≃ Fin k) (hn : ∀ i, 2 ≤ n i) (hd : 3 ≤ S.card)
    (hs : (k-1 + Height p S)*(2*Height p S+1) < Fintype.card (Cell n S)) :
    ∃ b : Nodes P Y (Coord p S), Confluence.Good (chart p S) univ b := by
  obtain ⟨z,hz,hi⟩ := many p hn hd hs
  let x (i : P ⊕ Y) := place p (z (e i))
  let b : Nodes P Y (Coord p S) := (fun i => x (.inl i),fun j => (x (.inr j)).1)
  refine ⟨b,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro w hw
  rw [augmented_apply] at hw
  obtain ⟨hw,hm⟩ := Prod.mk.inj hw
  let a : P ⊕ Y → Core p S := Sum.elim (fun i => ((w.1 i).1,(w.1 i).2.2))
    (fun j => (w.2 j,0))
  let c (l : Fin k) := convertData p (z l) (a (e.symm l))
  have hh : assemble (model p) z c = 0 := by
    rw [assemble_apply,← e.sum_comp,Fintype.sum_sum_type]
    rw [columns_apply] at hw
    simpa only [c,convert_apply p (hz _),Equiv.symm_apply_apply,
      actual,a,Sum.elim_inl,Sum.elim_inr,doublet_apply,Chart.hess_zero,add_zero]
      using (show (∑ i : P, doublet (chart p S) (x (.inl i)) (w.1 i)) +
        ∑ j : Y, tangent (chart p S) (x (.inr j)).1 (w.2 j) = 0 by
          simpa [b,block] using hw)
  have hc : c = 0 := hi (hh.trans (map_zero _).symm)
  have ha (i : P ⊕ Y) : a i = 0 := by
    apply convert_kernel p (hz (e i))
    simpa only [c,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun hc (e i)
  apply Prod.ext
  · funext i
    have hx := ha (Sum.inl i)
    have hl := congrArg Prod.fst hx
    have hr := congrArg Prod.snd hx
    refine Prod.ext hl (Prod.ext ?_ hr)
    simpa [marks] using congrFun hm i
  exact funext fun j => congrArg Prod.fst (ha (Sum.inr j))

end RankCompetition.TR05.Group.Mixed
