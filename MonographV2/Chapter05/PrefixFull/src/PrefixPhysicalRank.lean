import DoubleRecover
import DoubleEval
import PackedCert
open Polynomial Set Filter
open scoped Topology
open MF25.DoubleOrbit.Chart
namespace MF25.PrefixFreedom
noncomputable section
abbrev E (r : ℕ) := Fin (r+1) → ℝ
abbrev Key (r : ℕ) := ℕ × Option (Fin (r+1))
def entry {r : ℕ} (k : Key r) : Term (r+1) := match k.2 with
  | none => .lit k.1
  | some i => .lit k.1 + .param i
def realEntry {r : ℕ} (k : Key r) (z : E r) : ℝ := match k.2 with
  | none => k.1
  | some i => k.1 + z i
theorem entry_eq {r : ℕ} (k : Key r) (z : E r) (x : ℝ) : (entry k).ev x z = realEntry k z := by
  obtain ⟨a,_|i⟩ := k <;> simp [entry,realEntry]
theorem physical_open {r : ℕ} (e : Term (r+1)) (p : E r → Polynomial ℝ)
    (literal : ∀ z x, e.ev x z = (p z).eval x)
    (bd : ∀ z, (p z).natDegree ≤ r)
    {T : Set (E r)} (h : chart e '' T ∈ 𝓝 (chart e 0)) :
    (fun z => coords (r+1) (p z)) '' T ∈ 𝓝 (coords (r+1) (p 0)) := by
  let f (v : E r) := fun i : Fin (r+1) => (pack v).eval (i.val:ℝ)
  have he : f (coords (r+1) (p 0)) = chart e 0 := by
    funext i; dsimp [f]; rw [pack_coords _ (bd 0)]; exact (literal _ _).symm
  have hf : Tendsto f (𝓝 (coords (r+1) (p 0))) (𝓝 (chart e 0)) :=
    he ▸ sample_pack_cont.continuousAt
  have near : f ⁻¹' (chart e '' T) ∈ 𝓝 (coords (r+1) (p 0)) := hf h
  apply Filter.mem_of_superset near
  rintro v ⟨z,hz,hev⟩
  have ep : p z = pack v := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin (r+1) => (i.val:ℝ))
      (fun i j eq => Fin.ext (Nat.cast_inj.mp eq))
    · intro i; exact (literal z _).symm.trans (congrFun hev i)
    · simp only [Fintype.card_fin]; exact Nat.lt_succ_of_le (max_le (bd _) (pack_bound _))
  exact ⟨z,hz,(congrArg (coords (r+1)) ep).trans (coords_pack _)⟩
#print axioms physical_open
end
end MF25.PrefixFreedom
