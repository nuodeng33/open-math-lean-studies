import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import KSFinalAjNineteen

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

def graph (i : ℕ) := (i,amount i)

theorem graph_inj : Function.Injective graph :=
  fun _ _ he => congrArg Prod.fst he

theorem all_values (K : Type) [Field K] :
    {z : ℕ×ℕ | Pareto (nineteen K) z.1 z.2}=
      (↑(((Finset.range 20).erase 18).image graph) : Set (ℕ×ℕ)) := by
  ext z
  obtain ⟨x,y⟩ := z
  simp only [Set.mem_ofPred_eq,(nineteen_law K x y).1,Finset.mem_coe,Finset.mem_image,
    Finset.mem_erase,Finset.mem_range,graph,Prod.mk.injEq]
  constructor
  · rintro ⟨hx,hn,rfl⟩
    exact ⟨x,⟨hn,by omega⟩,rfl,rfl⟩
  rintro ⟨i,⟨hi,hj⟩,rfl,rfl⟩
  exact ⟨by omega,hi,rfl⟩

theorem hidden_values (K : Type) [Field K] :
    {z : ℕ×ℕ | Pareto (nineteen K) z.1 z.2 ∧ invisible (nineteen K) z.1 z.2}=
      (↑((Finset.Icc 1 17).image graph) : Set (ℕ×ℕ)) := by
  ext z
  obtain ⟨x,y⟩ := z
  simp only [Set.mem_ofPred_eq,(nineteen_law K x y).2,Finset.mem_coe,Finset.mem_image,
    Finset.mem_Icc,graph,Prod.mk.injEq]
  constructor
  · rintro ⟨hx,hn,rfl⟩
    exact ⟨x,⟨hx,hn⟩,rfl,rfl⟩
  rintro ⟨i,⟨hi,hj⟩,rfl,rfl⟩
  exact ⟨hi,hj,rfl⟩

theorem count_values (K : Type) [Field K] :
    {z : ℕ×ℕ | Pareto (nineteen K) z.1 z.2}.ncard=19 ∧
    {z : ℕ×ℕ | Pareto (nineteen K) z.1 z.2 ∧ invisible (nineteen K) z.1 z.2}.ncard=17 := by
  rw [all_values,hidden_values,Set.ncard_coe_finset,Set.ncard_coe_finset,
    Finset.card_image_of_injective _ graph_inj,Finset.card_image_of_injective _ graph_inj]
  decide

end ArtinJets
end
end KSFinal
