import StructureCompetition.StableCore.CoreEquivalence
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
For a fixed complex subspace, points that lie in no competitor cutting it
properly form one dense connected set. This also treats the zero subspace.
-/
open StructureCompetition Set Filter Topology Module
noncomputable section
namespace SupportChoice
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {B : Type} [TopologicalSpace B]

def clean (U : Submodule ℂ H) (S : Set (Submodule ℂ H)) : Set U :=
  ⋂ W ∈ S, ((↑(W.comap U.subtype) : Set U)ᶜ)

theorem clean_iff {U : Submodule ℂ H} {S : Set (Submodule ℂ H)} (x : U) :
    x ∈ clean U S ↔ ∀ W ∈ S, (x : H) ∉ W := by
  simp [clean]

theorem clean_dense [FiniteDimensional ℂ H] {U : Submodule ℂ H}
    {S : Set (Submodule ℂ H)} (hS : S.Finite) (hn : ∀ W ∈ S, ¬ U ≤ W) :
    Dense (clean U S) := by
  let : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  refine dense_biInter_of_isOpen (X := U) (f := fun W => (↑(W.comap U.subtype) : Set U)ᶜ)
      (fun W _ => (W.comap U.subtype).isClosed_of_finiteDimensional.isOpen_compl) hS.countable ?_
  · intro W hW
    rw [dense_iff_closure_eq, closure_compl]
    suffices interior (↑(W.comap U.subtype) : Set U) = ∅ by rw [this,compl_empty]
    by_contra h
    exact hn W hW (Submodule.comap_subtype_eq_top.mp
      ((W.comap U.subtype).eq_top_of_nonempty_interior' (ne_empty_iff_nonempty.mp h)))

def line {U : Submodule ℂ H} (x y : U) (z : ℂ) : U := x + z • (y - x)

theorem line_hit {U : Submodule ℂ H} {x : U} (y : U) {W : Submodule ℂ H}
    (hx : (x : H) ∉ W) : {z : ℂ | (line x y z : H) ∈ W}.Subsingleton := by
  intro u hu v hv
  by_contra he
  change (x : H) + u • ((y : H) - x) ∈ W at hu
  change (x : H) + v • ((y : H) - x) ∈ W at hv
  have hw := W.sub_mem hu hv
  rw [add_sub_add_left_eq_sub, ← sub_smul] at hw
  have hd := (W.smul_mem_iff (sub_ne_zero.mpr he)).mp hw
  apply hx
  simpa using W.sub_mem hu (W.smul_mem u hd)

theorem clean_preconnected {U : Submodule ℂ H} {S : Set (Submodule ℂ H)}
    (hS : S.Finite) : IsPreconnected (clean U S) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let Bad := ⋃ W ∈ S, {z : ℂ | (line x y z : H) ∈ W}
  have fin : Bad.Finite := hS.biUnion fun W hW =>
    (line_hit y ((clean_iff x).mp hx W hW)).finite
  have conn : IsConnected Badᶜ := by
    apply fin.countable.isConnected_compl_of_one_lt_rank
    rw [← finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hit (z : ℂ) : z ∈ Badᶜ ↔ line x y z ∈ clean U S := by
    simp [Bad, clean_iff]
  have e0 : line x y 0 = x := by simp [line]
  have e1 : line x y 1 = y := by simp [line]
  have hc : Continuous (line x y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine ⟨line x y '' Badᶜ, ?_, ⟨0, (hit _).mpr (e0.symm ▸ hx), e0⟩,
    ⟨1, (hit _).mpr (e1.symm ▸ hy), e1⟩, conn.isPreconnected.image _ hc.continuousOn⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (hit z).mp hz

end SupportChoice
