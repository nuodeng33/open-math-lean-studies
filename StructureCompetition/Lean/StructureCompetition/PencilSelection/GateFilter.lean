module

public import StructureCompetition.PencilSelection.GateCeiling

/-!
# The finite test for the seven labelled products

SEVEN-FLAG.md §1. Branch only at repeated degrees. On the final move
an absent pivot 44 must itself be inserted. The terminal bound keeps
all and only the old readout positions of degree at most 44.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def flagFour : GateWord := [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]

def flagSix : GateWord := (12,12,20)::(12,12,24)::flagFour

def flagSeven : GateWord := (24,20,44)::flagSix

def gateChoices (r : ℕ) (D : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  if r=0 ∧ 44 ∉ D then {44}
  else if a+b ∈ D then Finset.range (a+b) else {a+b}

def correctWord (l : GateWord) : Prop :=
  44 ∈ gatePivots l →
    45 ≤ gateSpent l + ((gatePivots l).filter (fun i => i ≤ 44)).card → l = flagSeven

instance (l : GateWord) : Decidable (correctWord l) := by
  unfold correctWord
  infer_instance

def gateFilter : ℕ → GateWord → Bool
  | 0,l => decide (correctWord l)
  | r+1,l => decide (∀ a ∈ gatePivots l, ∀ b ∈ gatePivots l, 0 < b → b ≤ a →
      ∀ z ∈ gateChoices r (gatePivots l) a b, DropTest (gatePivots l) a b z →
        gateRoom ((a,b,z)::l) r → gateFilter r ((a,b,z)::l) = true)

variable {l : GateWord} {V : Reg} {a b z r : ℕ} {D : Finset ℕ} {p : ℝ[X]}

theorem Move.choice (h : Move D a b z) (hf : r=0 → 44 ∈ insert z D) :
    z ∈ gateChoices r D a b := by
  obtain ⟨_,_,_,_,hz,hb,ht,_⟩ := h
  unfold gateChoices
  split
  next he =>
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp (hf he.1)).resolve_right he.2).symm
  split
  next hh =>
    exact Finset.mem_range.mpr (lt_of_le_of_ne hb (fun he => hz (he.symm ▸ hh)))
  next hh => exact Finset.mem_singleton.mpr (ht.resolve_right hh)

theorem GateHistory.filtered (h : GateHistory l V) (hh : gateFilter 7 [] = true)
    (he : r+l.length = 7) (hr : gateRoom l r) (hf : r=0 → 44 ∈ gatePivots l) :
    gateFilter r l = true := by
  induction h generalizing r with
  | start =>
    rw [List.length_nil,Nat.add_zero] at he
    exact he.symm ▸ hh
  | push prev _ _ _ _ _ hm _ ih =>
    rw [List.length_cons] at he
    have hx := ih (r := r+1) (by omega) (prev.pre_room hm hr) (by omega)
    rw [gateFilter,decide_eq_true_eq] at hx
    exact hx _ hm.1 _ hm.2.1 hm.2.2.1 hm.2.2.2.1 _ (hm.choice hf) hm.2.2.2.2 hr

theorem GateHistory.recognize (h : GateHistory l V) (hh : gateFilter 7 [] = true)
    (hl : l.length ≤ 7) (hp : p ∈ V) (hd : p.natDegree = 44)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 45 => p.coeff i.val)) : l = flagSeven := by
  obtain ⟨he,hr⟩ := h.length_seven hl hp hd hi
  obtain ⟨hz,hk⟩ := h.funded.end_test hp hd hi
  have hx := h.filtered hh (r := 0) (by omega) hr (fun _ => hz)
  rw [gateFilter,decide_eq_true_eq] at hx
  exact hx hz hk

end
end StructureCompetition.PencilSelection
