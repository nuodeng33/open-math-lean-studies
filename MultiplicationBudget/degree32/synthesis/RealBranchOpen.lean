import Mathlib.Topology.Continuous
import Mathlib.Data.Fin.Tuple.Basic

/-! Topological step from four regular inverse branches and one extra real
preimage to an open set with five regular preimages. -/
namespace MF25.RealBranchOpen
open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The extra preimage in V may be singular. Regular points are dense and
open, and the map restricted to them is locally open. -/
theorem add_regular_branch {f : X → Y} (hf : Continuous f)
    {G V : Set X} {O : Set Y} (hG : IsOpen G) (hd : Dense G)
    (ho : ∀ U : Set X, IsOpen U → U ⊆ G → IsOpen (f '' U))
    (hV : IsOpen V) (hO : IsOpen O) (extra : (V ∩ f ⁻¹' O).Nonempty)
    {n : ℕ}
    (known : ∀ y ∈ O, ∃ v : Fin n → X, Function.Injective v ∧
      ∀ j, v j ∉ V ∧ v j ∈ G ∧ f (v j) = y) :
    ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ O ∧
      ∀ y ∈ W, ∃ w : Fin (n+1) → X, Function.Injective w ∧
        ∀ j, w j ∈ G ∧ f (w j) = y := by
  let U := (V ∩ f ⁻¹' O) ∩ G
  have hbase := hV.inter (hO.preimage hf)
  obtain ⟨x₀, hxG, hx₀⟩ := hd.exists_mem_open hbase extra
  have hU : IsOpen U := hbase.inter hG
  have hsub : f '' U ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1.2
  refine ⟨f '' U, ho U hU (fun _ hx => hx.2), ⟨f x₀, x₀, ⟨hx₀,hxG⟩, rfl⟩,
    hsub, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨v, hinj, hv⟩ := known (f x) hx.1.2
  have hnew : x ∉ range v := by
    rintro ⟨j, rfl⟩
    exact (hv j).1 hx.1.1
  refine ⟨Fin.cons x v, Fin.cons_injective_iff.mpr ⟨hnew,hinj⟩, ?_⟩
  exact Fin.cases (by simpa using And.intro hx.2 (rfl : f x = f x))
    (fun j => by simpa using (hv j).2)

#print axioms add_regular_branch
end MF25.RealBranchOpen
