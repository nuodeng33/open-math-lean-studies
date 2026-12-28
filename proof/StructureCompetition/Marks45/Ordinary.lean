module

public import StructureCompetition.Marks45.History

/-!
# Compatibility with the ordinary seven-product model

NIL-PHYSICAL-44.md §1. The coefficient pair recovers the same
fourth-product space through PAIR-OBSTRUCTION (7a). Both the ordinary
output and the unrestricted seven-product image retain the full readout.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {t U e : ℝ[X]} {A B D μ r : ℝ} {z : Chart}

theorem Table.recover (h : Table t U A B D μ) (hi : Inputs t U) (hs : Strict z) :
    OrdinaryPair (F t U z) (G t U z) ∧
      recoveredSpace (F t U z) (G t U z) = fourth t U z.1 := by
  obtain ⟨S,hS⟩ := h.fast hi hs.fourth
  obtain ⟨p,q,hn,hp,hq⟩ := real_pair.mp hs.distinct
  have hu := h.marked (hs.split p hp)
  have hv := h.marked (hs.split q hq)
  rw [at_position t U hp] at hu
  rw [at_position t U hq] at hv
  obtain ⟨W,hw,hd,he⟩ := ordered_trace (a:=z.1 8) S (hi.standard z) hn hu hv
  have ht : W.prefixData.T.height = 12 := by rw [hw,hS]
  have hf : F t U z ∈ W.output := by rw [he];exact new_mem _ _
  have hg : G t U z ∈ W.output := by rw [he];exact old_mem (new_mem _ _)
  exact ⟨⟨_,W,hf,hg,ht,hd⟩,W.recovery ht hd hf hg (hi.standard z) (hi.upper z).zero⟩

theorem Table.ordinary (h : Table t U A B D μ) (hi : Inputs t U) (hs : Strict z)
    (he : e ∈ early) (hr : r ≠ 0) (u : ℝ) :
    OrdinaryOutput (restore t U z e r u) := by
  obtain ⟨hp,hv⟩ := h.recover hi hs
  have hm : C r*(freePart t U z.1+e) ∈ recoveredSpace (F t U z) (G t U z) := by
    rw [hv]
    exact mul_C_mem _ ((fourth _ _ _).add_mem (freePart_mem _ _ _) (old_mem (old_mem he)))
  exact ⟨_,_,_,r,u,hi.standard z,(hi.upper z).zero,hp,hm,hr,by
    rw [restore,output,add_assoc,mul_add]⟩

theorem physical_image (a b c τ : ℝ) (hs : Strict z) (he : e ∈ early)
    (hr : r ≠ 0) (u : ℝ) :
    let y := restore (X^4+C a*X^2+C b*X+C c) (C τ*X) z e r u
    coefficients y ∈ ordinaryImage ∩ allSevenImage := by
  obtain ⟨hd,pr⟩ := physical_restore a b c τ hs he hr u
  exact ⟨⟨_,(table_rule a b c τ).ordinary (physical_inputs a b c τ) hs he hr u,rfl⟩,
    ⟨_,hd,pr,rfl⟩⟩

end
end StructureCompetition.Marks45
