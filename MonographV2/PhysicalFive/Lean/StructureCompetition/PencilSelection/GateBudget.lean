module

public import StructureCompetition.PencilSelection.GatePrice

/-!
# A field and a reduced basis at each step of the real sieve

SEVEN-FLAG.md §1. Either route to a basis pays for at most
the cheaper number of positions. The fields on the two routes
are allowed to differ. The argument tracks only an upper bound
for the number of real generators.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Funded (V : Reg) (D : Finset ℕ) (k : ℕ) : Prop :=
  ∃ (e : ℕ → ℝ[X]) (s : Finset ℝ), GateRows V D e ∧ Recorded s D e ∧ s.card ≤ k

def Move (D : Finset ℕ) (a b z : ℕ) :=
  a ∈ D ∧ b ∈ D ∧ 0 < b ∧ b ≤ a ∧ DropTest D a b z

instance (D : Finset ℕ) (a b z : ℕ) : Decidable (Move D a b z) := by
  unfold Move
  infer_instance

variable {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {s : Finset ℝ}
  {p q w : ℝ[X]} {z k n : ℕ}

theorem funded_start : Funded initial {0,1} 0 :=
  ⟨_,∅,gate_initial,fun i _ => known_X_pow _ i,le_rfl⟩

theorem Recorded.with_column (hr : Recorded s D e) (hw : Known s w) (z : ℕ) :
    Recorded s (insert z D) (insertColumn e z w) := by
  intro j hj
  rw [insertColumn]
  split
  · exact hw
  next hn =>
    have hh := hr j ((Finset.mem_insert.mp hj).resolve_left hn)
    exact hh.sub (hw.scale (hh _))

theorem Recorded.pay_product (hr : Recorded s D e) (hp : Known s p) :
    Known s (reducedColumn D e p) :=
  (hp.sub (hr.project (fun _ _ => hp _))).monic _

theorem Funded.step (h : Funded V D k) (hv : Program initial n V)
    (hp : GateInput V p) (hq : GateInput V q) (hl : q.natDegree ≤ p.natDegree)
    (hn : p*q ∉ V) :
    ∃ z, Move D p.natDegree q.natDegree z ∧
      Funded (augment V (p*q)) (insert z D) (k+gatePrice D p.natDegree q.natDegree z) := by
  obtain ⟨e,s,hg,hr,hk⟩ := h
  let z := (rowRemainder D e (p*q)).natDegree
  have hm : Move D p.natDegree q.natDegree z :=
    ⟨hg.shape p hp.mem hp.monic.ne_zero,hg.shape q hq.mem hq.monic.ne_zero,
      hq.positive,hl,hg.drop_test hv hp hq hn⟩
  obtain ⟨hw,hd,he,_,hs⟩ := hg.new_column hn
  refine ⟨z,hm,?_⟩
  unfold gatePrice
  rcases le_total ((lowInputs D p.natDegree).card+(lowInputs D q.natDegree).card)
    (openRows D p.natDegree q.natDegree z).card with hu|hu
  · rw [min_eq_left hu]
    obtain ⟨t,ht,hf,hc⟩ := hr.product hg hp hq
    have hi := hr.mono ht
    exact ⟨_,t,hs,hi.with_column (hi.pay_product hf) z,by omega⟩
  rw [min_eq_right hu]
  have hh := hr.pay_rows hg hv (show SameRow V p.natDegree p from ⟨hp.mem,hp.monic,rfl⟩)
    (show SameRow V q.natDegree q from ⟨hq.mem,hq.monic,rfl⟩) rfl hw hd he
  exact ⟨_,_,hs,(hr.mono (incl_record ..)).with_column hh z,
    (record_size ..).trans (Nat.add_le_add_right hk _)⟩

theorem Funded.end_test (h : Funded V D k) (hp : p ∈ V) (hd : p.natDegree = 44)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 45 => p.coeff i.val)) :
    44 ∈ D ∧ 45 ≤ k+(D.filter (fun i => i ≤ 44)).card := by
  obtain ⟨e,s,hg,hr,hk⟩ := h
  have hn : p ≠ 0 := by intro he;rw [he,natDegree_zero] at hd;omega
  exact ⟨hd ▸ hg.shape p hp hn,(hr.finish hg hp hd hi).trans (Nat.add_le_add_right hk _)⟩

end
end StructureCompetition.PencilSelection
