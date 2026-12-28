module

public import StructureCompetition.PencilSelection.SelectionTheorem

/-!
# A finite filter for the five-gate degree-twenty-four image

PENCIL-SELECTION.md §4. Test effective real gate histories at the
automatic ceiling. At the last gate even all the readout coefficients
combined with the recorded field cost at most twenty-four parameters.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def reaches24 (l : GateWord) (r : ℕ) : Prop :=
  24 ≤ gateHeight (gatePivots l) * 2^r

instance (l : GateWord) (r : ℕ) : Decidable (reaches24 l r) := by
  unfold reaches24
  infer_instance

def fiveChoices (D : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  if a+b ∈ D then Finset.range (a+b) else {a+b}

def fiveFilter : ℕ → GateWord → Bool
  | 0,l => decide (24 ∈ gatePivots l → gateSpent l + (gatePivots l).card ≤ 24)
  | r+1,l => decide (∀ a ∈ gatePivots l, ∀ b ∈ gatePivots l, 0 < b → b ≤ a →
      ∀ z ∈ fiveChoices (gatePivots l) a b, DropTest (gatePivots l) a b z →
        reaches24 ((a,b,z)::l) r → fiveFilter r ((a,b,z)::l) = true)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem five_checked : fiveFilter 5 [] = true := by decide +kernel

variable {l : GateWord} {V : Reg} {a b z r : ℕ} {D : Finset ℕ} {p : ℝ[X]}

theorem Move.five (h : Move D a b z) : z ∈ fiveChoices D a b := by
  obtain ⟨_,_,_,_,hz,hb,ht,_⟩ := h
  unfold fiveChoices
  split
  next hh =>
    exact Finset.mem_range.mpr (lt_of_le_of_ne hb (fun he => hz (he.symm ▸ hh)))
  next hh => exact Finset.mem_singleton.mpr (ht.resolve_right hh)

theorem GateHistory.five_filter (h : GateHistory l V)
    (he : r+l.length = 5) (hr : reaches24 l r) : fiveFilter r l = true := by
  induction h generalizing r with
  | start =>
    rw [List.length_nil,Nat.add_zero] at he
    exact he.symm ▸ five_checked
  | push prev _ _ _ _ _ hm _ ih =>
    rw [List.length_cons] at he
    have hx := ih (r := r+1) (by omega) (by
      unfold reaches24 at hr ⊢
      rw [pow_succ',← mul_assoc]
      exact hr.trans (Nat.mul_le_mul_right _ hm.doubles))
    rw [fiveFilter,decide_eq_true_eq] at hx
    exact hx _ hm.1 _ hm.2.1 hm.2.2.1 hm.2.2.2.1 _ hm.five hm.2.2.2.2 hr

theorem GateHistory.five_cost (h : GateHistory l V)
    (hl : l.length ≤ 5) (hp : p ∈ V) (hd : p.natDegree = 24) :
    gateSpent l + (gatePivots l).card ≤ 24 := by
  have he : l.length = 5 := by
    by_contra hn
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show l.length ≤ 4 by omega)
    have hh' := (program_degree h.program p hp).trans hh
    omega
  have hn : p ≠ 0 := by intro hz;rw [hz,natDegree_zero] at hd;omega
  obtain ⟨_,_,hr,_⟩ := h.funded
  have ht : 24 ∈ gatePivots l := hd ▸ hr.shape p hp hn
  have hk := h.five_filter (r := 0) (by omega)
    (by rw [reaches24,pow_zero,mul_one];exact Finset.le_sup (f := id) ht)
  rw [fiveFilter,decide_eq_true_eq] at hk
  exact hk ht

end
end StructureCompetition.PencilSelection
