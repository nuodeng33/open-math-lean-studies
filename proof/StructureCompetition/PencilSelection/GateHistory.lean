module

public import StructureCompetition.PencilSelection.GateBudget

/-!
# A labelled effective history of an arbitrary real program

SEVEN-FLAG.md §1. Store newest steps first. A label records the two input
degrees in decreasing order and the new pivot after elimination. Even
when a product adds no direction, omitting it preserves the full space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev GateWord := List (ℕ × ℕ × ℕ)

def gatePivots : GateWord → Finset ℕ
  | [] => {0,1}
  | (_,_,z)::l => insert z (gatePivots l)

def gateSpent : GateWord → ℕ
  | [] => 0
  | (a,b,z)::l => gateSpent l + gatePrice (gatePivots l) a b z

inductive GateHistory : GateWord → Reg → Prop
  | start : GateHistory [] initial
  | push {l : GateWord} {V : Reg} {p q : ℝ[X]} {a b z : ℕ}
      (prev : GateHistory l V) (hp : GateInput V p) (hq : GateInput V q)
      (ha : p.natDegree = a) (hb : q.natDegree = b) (hn : p*q ∉ V)
      (step : Move (gatePivots l) a b z)
      (pay : Funded (augment V (p*q)) (gatePivots ((a,b,z)::l)) (gateSpent ((a,b,z)::l))) :
      GateHistory ((a,b,z)::l) (augment V (p*q))

variable {l : GateWord} {V : Reg} {n : ℕ}

theorem GateHistory.funded (h : GateHistory l V) : Funded V (gatePivots l) (gateSpent l) := by
  cases h with
  | start => exact funded_start
  | push _ _ _ _ _ _ _ pay => exact pay

theorem GateHistory.program (h : GateHistory l V) : Program initial l.length V := by
  induction h with
  | start => exact .start
  | push _ hp hq _ _ _ _ _ ih => exact ih.gate hp.mem hq.mem

theorem recorded_history (hv : Program initial n V) :
    ∃ l : GateWord, GateHistory l V ∧ l.length ≤ n := by
  induction hv with
  | start => exact ⟨[],.start,le_rfl⟩
  | @gate k U p q h hp hq ih =>
    obtain ⟨l,hl,hk⟩ := ih
    by_cases hn : p*q ∈ U
    · rw [show augment U (p*q) = U from le_antisymm (augment_le le_rfl hn) le_sup_left]
      exact ⟨l,hl,hk.trans (Nat.le_succ _)⟩
    obtain ⟨f,g,hf,hg,ho,hu,he⟩ := ordered_gate (program_contains h initial_one) hp hq hn
    rw [he]
    obtain ⟨z,hm,hs⟩ := hl.funded.step h hf hg ho hu
    exact ⟨(f.natDegree,g.natDegree,z)::l,.push hl hf hg rfl rfl hu hm hs,
      Nat.succ_le_succ hk⟩

theorem GateHistory.card (h : GateHistory l V) : (gatePivots l).card = l.length + 2 := by
  induction h with
  | start => rfl
  | push _ _ _ _ _ _ hm _ ih =>
    rw [gatePivots,Finset.card_insert_of_notMem hm.2.2.2.2.1,ih,List.length_cons]

theorem GateHistory.cap (h : GateHistory l V) (hm : ∀ i ∈ gatePivots l, i ≤ n) :
    bounded V n := by
  obtain ⟨_,_,hr,_⟩ := h.funded
  exact hr.bounded hm

theorem GateHistory.realize (h : GateHistory l V) (hn : n ∈ gatePivots l) :
    ∃ p ∈ V, p.natDegree = n := by
  obtain ⟨_,_,hr,_⟩ := h.funded
  exact ⟨_,hr.stored n hn,hr.degree hn⟩

end
end StructureCompetition.PencilSelection
