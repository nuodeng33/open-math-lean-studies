module

public import RankCompetition.TR05.JetRows
public import RankCompetition.TR05.JetShrink

/-!
A frame with a bounded number of blocks and at least one nontrivial block.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Replicate
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

def ExistsAt (p : Full n) (S : Finset (Fin d)) (t k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : I → ℕ), (∀ i, 0 < b i) ∧
    (∑ j, b j) = t ∧ Fintype.card I ≤ k ∧ Fintype.card I < t ∧ FullFrame (chart p S) b

theorem ExistsAt.down (h : ExistsAt p S t k) (hr : 2 ≤ r) (hl : r ≤ t) :
    ExistsAt p S r k := by
  obtain ⟨I,U,b,_,rfl,hk,hh,hf⟩ := h
  obtain ⟨A,v,hv,hv',he,hu⟩ := keep hr hl hh
  refine ⟨A,inferInstance,v,hv,he,?_,hu,hf.restrict (Function.Embedding.subtype (· ∈ A)) hv'⟩
  exact (Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun j => j ∈ A))).trans hk

variable {J I : Type} [Fintype I] [Fintype J] [DecidableEq J]
def copies (b : I → ℕ) (x : J × I) := b x.2

omit [DecidableEq J] in
theorem copy_sum (b : I → ℕ) :
    (∑ i : J × I, copies b i) = Fintype.card J * ∑ j, b j := by
  rw [Fintype.sum_prod_type]
  simp [copies]

theorem copy_at (b : I → ℕ) (j : J) :
    (∑ i ∈ fiber (Prod.fst : J × I → J) j, copies b i) = ∑ i, b i := by
  unfold fiber
  rw [sum_filter,Fintype.sum_prod_type,sum_comm]
  simp [copies]

theorem copy_row (j : J) : (fiber (Prod.fst : J × I → J) j).card = Fintype.card I := by
  simpa [copies] using copy_at (I:=I) (fun _ => 1) j

def choose (j : J) : ↥(fiber (Prod.fst : J × I → J) j) ↪ I where
  toFun x := x.val.2
  inj' := by
    intro x y he
    exact Subtype.ext (Prod.ext ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm) he)

end Replicate

end RankCompetition.TR05.Jet
