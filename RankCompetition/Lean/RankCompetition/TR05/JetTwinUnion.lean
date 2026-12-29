module

public import RankCompetition.TR05.JetTwinClimb

/-!
Collect unrelated full partitions, one on each row, including their actual lengths.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Twin
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane

variable {J : Type} [Fintype J] [DecidableEq J]
    {U : J → Type} [∀ j, Fintype (U j)]

def union (g : ∀ a, U a → ℕ) (w : Σ j, U j) := g w.1 w.2

omit [DecidableEq J] in
theorem union_total (g : ∀ a, U a → ℕ) :
    ∑ i, union g i = ∑ a, ∑ j, g a j := by
  rw [Fintype.sum_sigma]
  rfl

theorem union_one (g : ∀ a, U a → ℕ) (a : J) :
    ∑ i ∈ fiber (@Sigma.fst J U) a, union g i = ∑ j, g a j := by
  unfold fiber
  rw [sum_filter,Fintype.sum_sigma,sum_eq_single_of_mem a (mem_univ a)]
  · simp [union]
  intro b _ h
  simp [h]

theorem union_card (a : J) :
    (fiber (@Sigma.fst J U) a).card = Fintype.card (U a) := by
  simpa [union] using union_one (U:=U) (fun _ _ => 1) a

theorem union_frame {g : ∀ a, U a → ℕ} (h : ∀ a, FullFrame (chart p S) (g a))
    (a : J) : FullFrame (chart p S) (localSize (union g) (fiber (@Sigma.fst J U) a)) := by
  let f (x : ↥(fiber (@Sigma.fst J U) a)) : U a :=
    (show x.val.1 = a from (mem_filter.mp x.property).2) ▸ x.val.2
  have he (x) : Sigma.mk a (f x) = x.val := by
    obtain ⟨⟨j,v⟩,h⟩ := x
    have hh : j = a := (mem_filter.mp h).2
    subst j
    rfl
  have hi : Function.Injective f := by
    intro x y heq
    exact Subtype.ext ((he x).symm.trans ((congrArg _ heq).trans (he y)))
  apply (h a).restrict ⟨f,hi⟩
  intro x
  change union g x.val ≤ union g ⟨a,f x⟩
  rw [he]

end Twin

end RankCompetition.TR05.Jet
