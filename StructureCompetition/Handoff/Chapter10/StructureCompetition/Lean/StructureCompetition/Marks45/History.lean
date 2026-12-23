module

public import StructureCompetition.Marks45.Restoration
public import StructureCompetition.PencilSelection.TrialPair

/-!
# The two reciprocal values produce a direct six-gate history

NIL-PHYSICAL-44.md §1. This is a connection with the original
PAIR-OBSTRUCTION readout model. Inputs may include reciprocal zero.
The original fifth and sixth products retain all their low terms.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {R : Reg} {p q a : ℝ} {f g : ℝ[X]}

theorem ordered_trace (S : FastFour R) (hs : StandardPair f g) (hn : p ≠ q)
    (hp : oneProduct R (secant a p f g)) (hq : oneProduct R (secant a q f g)) :
    ∃ W : SixPair R, W.prefixData = S ∧ W.direct ∧ W.output = plane R f g := by
  obtain ⟨u,hu,v,hv,h₁⟩ := hp
  obtain ⟨x,hx,y,hy,h₂⟩ := hq
  have he : pairSpan R (u*v) (x*y) = plane R f g := by
    rw [← plane_secant hn R a,augment_eq h₁]
    exact (augment_eq (old_mem h₂)).symm
  have hf : f ∈ pairSpan R (u*v) (x*y) := he.symm ▸ (show f ∈ plane R f g from new_mem _ _)
  have hg : g ∈ pairSpan R (u*v) (x*y) := he.symm ▸ (show g ∈ plane R f g from old_mem (new_mem _ _))
  have hb : bounded R 16 := program_degree S.program
  have hm := (pair_change hb hf hg (hs.minor.trans_ne one_ne_zero)).1
  have bd := pair_upper hb hf hg (hs.minor.trans_ne one_ne_zero) hs.deg1.le
    (hs.deg2.trans_le (by decide))
  exact ⟨⟨S,u,v,x,y,hu,hv,old_mem hx,old_mem hy,hm,
    bd _ (old_mem (new_mem _ _)),bd _ (new_mem _ _)⟩,rfl,⟨hx,hy⟩,he⟩

variable {t U : ℝ[X]} {A B D μ : ℝ} {z : Chart}

theorem Table.fast (h : Table t U A B D μ) (h₁ : Inputs t U)
    {w : Eleven} (hp : pivot w ≠ 0) :
    ∃ S : FastFour (fourth t U w), S.T.height = 12 := by
  have hh := (h₁.twelve w).degree
  have ht : T t U w ∈ fourth t U w := new_mem _ _
  obtain ⟨S⟩ := fast_four (h.fourth_program hp) (fun low =>
    (low _ ht).not_gt (by rw [hh];decide))
  have h₃ : bounded (third t U w) 8 := program_degree (h.third_program w)
  have hb : bounded (fourth t U w) 12 :=
    bounded_augment (bounded_mono h₃ (by decide)) hh.le
  have hm := hb S.T.gen (Eq.mp (congrArg (fun E : Reg => S.T.gen ∈ E) S.T.last.symm)
    (new_mem _ _))
  exact ⟨S,le_antisymm hm (hh.symm.trans_le (S.T.bound _ ht))⟩

end
end StructureCompetition.Marks45
