module

public import RankCompetition.TR05.BandRoom
public import RankCompetition.TR05.MixedStart

/-!
Start with the generic rank theorem for mixed blocks, then optionally
retain just the ordinary tangent in some of the blocks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block RankCompetition.TR05.Group.Growth
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

theorem seed (p : Full n) (hn : ∀ i, 2 ≤ n i) (hd : 3 ≤ S.card)
    (hs : (k-1 + Height p S)*(2*Height p S+1) < Fintype.card (Cell n S)) :
    Fits (chart p S) k := by
  obtain ⟨z,hz,hi⟩ := Mixed.many p hn hd hs
  refine ⟨fun i => Mixed.place p (z i),?_⟩
  intro u hu
  let v := fun i => Mixed.convertData p (z i) (u i)
  have hh : assemble (Mixed.model p) z v = 0 := by
    rw [assemble_apply]
    simp only [v,Mixed.convert_apply p (hz _)]
    exact hu
  have hv := hi (hh.trans (map_zero _).symm)
  exact funext fun i => Mixed.convert_kernel p (hz i) (u i) (congrFun hv i)

variable {C : Chart K Q}

theorem Fits.good {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
    (h : Fits C k) (e : P ⊕ Y ≃ Fin k) :
    ∃ z : Nodes P Y K, Confluence.Good C univ z := by
  obtain ⟨x,hx⟩ := h
  let z : Nodes P Y K := (fun i => x (e (.inl i)),fun j => (x (e (.inr j))).1)
  refine ⟨z,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro w hw
  rw [augmented_apply] at hw
  obtain ⟨hw,hm⟩ := Prod.mk.inj hw
  let a : P ⊕ Y → Local K := Sum.elim (fun i => ((w.1 i).1,(w.1 i).2.2))
    (fun j => (w.2 j,0))
  have ha : a ∘ e.symm = 0 := by
    apply hx
    rw [← e.sum_comp,Fintype.sum_sum_type]
    rw [columns_apply] at hw
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,a,Sum.elim_inl,Sum.elim_inr,
      main_formula,doublet_apply,Chart.hess_zero,add_zero] using
      (show (∑ i : P, doublet C (x (e (.inl i))) (w.1 i)) +
        ∑ j : Y, tangent C (x (e (.inr j))).1 (w.2 j) = 0 by simpa [z,block] using hw)
  have hc (i) : a i = 0 := by simpa using congrFun ha (e i)
  apply Prod.ext
  · funext i
    have hi := hc (Sum.inl i)
    have hj := congrArg Prod.fst hi
    have hl := congrArg Prod.snd hi
    refine Prod.ext hj (Prod.ext ?_ hl)
    simpa [marks] using congrFun hm i
  exact funext fun j => congrArg Prod.fst (hc (Sum.inr j))

end RankCompetition.TR05.Confluence.Band
