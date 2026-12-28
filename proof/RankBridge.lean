module
public import DoubleRecover
public import DoubleEval
public import TiltedDegree

@[expose] public section

open Polynomial Set Filter
open scoped Topology
open MF25.DoubleOrbit.Chart
namespace MF25.ChapterSix.OpenRanks
noncomputable section
abbrev E := Fin 57 → ℝ
abbrev Key := ℕ × Option (Fin 57)
def entry (k : Key) : Term 57 := match k.2 with
  | none => .lit k.1
  | some i => .lit k.1 + .param i
def realEntry (k : Key) (z : E) : ℝ := match k.2 with
  | none => k.1
  | some i => k.1 + z i
theorem entry_eq (k : Key) (z : E) (x : ℝ) : (entry k).ev x z = realEntry k z := by
  obtain ⟨a,_|i⟩ := k <;> simp [entry,realEntry]
/-- Sample values 0,...,56 and the ORIGINAL degree cap (not the syntactic
term bound, which does not recognize cancellation) transfer a regular point
to a real neighborhood of coefficient vectors. -/
theorem physical_open (e : Term 57) (p : E → Polynomial ℝ)
    (literal : ∀ z x, e.ev x z = (p z).eval x)
    (bd : ∀ z, (p z).natDegree ≤ 56)
    {T : Set E} (h : chart e '' T ∈ 𝓝 (chart e 0)) :
    (fun z => coords 57 (p z)) '' T ∈ 𝓝 (coords 57 (p 0)) := by
  let f (v : E) := fun i : Fin 57 => (pack v).eval (i.val:ℝ)
  have he : f (coords 57 (p 0)) = chart e 0 := by
    funext i; dsimp [f]; rw [pack_coords _ (bd 0)]; exact (literal _ _).symm
  have hf : Tendsto f (𝓝 (coords 57 (p 0))) (𝓝 (chart e 0)) :=
    he ▸ sample_pack_cont.continuousAt
  have near : f ⁻¹' (chart e '' T) ∈ 𝓝 (coords 57 (p 0)) := hf h
  apply Filter.mem_of_superset near
  rintro v ⟨z,hz,hev⟩
  have ep : p z = pack v := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin 57 => (i.val:ℝ))
      (fun i j eq => Fin.ext (Nat.cast_inj.mp eq))
    · intro i; exact (literal z _).symm.trans (congrFun hev i)
    · simp only [Fintype.card_fin]; exact Nat.lt_succ_of_le (max_le (bd _) (pack_bound _))
  exact ⟨z,hz,(congrArg (coords 57) ep).trans (coords_pack _)⟩
#print axioms physical_open
end
end MF25.ChapterSix.OpenRanks
