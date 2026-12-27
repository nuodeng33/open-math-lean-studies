module

public import StructureCompetition.RealProjection.Maps

/-! Finite-dimensional real quantifier elimination and the projection theorem. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace Semi

variable {P : E × F → Prop}

lemma exists_span (h : Semi P) (s : Finset F) :
    Semi (fun v : E × F => ∃ y ∈ Submodule.span ℝ (s : Set F), P (v.1,v.2+y)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.coe_empty,Submodule.span_empty,Submodule.mem_bot,
      exists_eq_left,add_zero,Prod.mk.eta] using h
  | @insert u s hu ih =>
    let g := fun x : (E × F) × ℝ => (x.1.1,x.1.2+x.2 • u)
    have hg : PMap g :=
      (PMap.fst.comp PMap.fst).prod ((PMap.snd.comp PMap.fst).add
        (PMap.smul PMap.snd.scalar (PMap.const u)))
    refine (ih.preimage hg).exists_real.congr ?_
    intro v
    rw [Finset.coe_insert]
    constructor
    · rintro ⟨t,y,hy,hp⟩
      refine ⟨t • u + y,Submodule.mem_span_insert.mpr ⟨t,y,hy,rfl⟩,?_⟩
      rw [← add_assoc]
      exact hp
    · rintro ⟨y,hy,hp⟩
      obtain ⟨t,z,hz,rfl⟩ := Submodule.mem_span_insert.mp hy
      exact ⟨t,z,hz,by rw [← add_assoc] at hp; exact hp⟩

variable [FiniteDimensional ℝ F]

theorem exists_vector (h : Semi P) : Semi (fun x => ∃ y, P (x,y)) := by
  obtain ⟨s,he⟩ := (Module.Finite.fg_top (R := ℝ) (M := F))
  have hg : PMap (fun x : E => (x,(0:F))) := PMap.id.prod (PMap.const _)
  have hi := (h.exists_span s).preimage hg
  simpa [he] using hi

theorem forall_vector (h : Semi P) : Semi (fun x => ∀ y, P (x,y)) :=
  h.neg.exists_vector.neg.congr (by simp)

theorem project_fst {S : Set (E × F)} (h : Semi (fun v => v ∈ S)) :
    Semi (fun x => x ∈ Prod.fst '' S) := by
  apply h.exists_vector.congr
  intro x
  exact ⟨fun ⟨y,hp⟩ => ⟨(x,y),hp,rfl⟩, by rintro ⟨⟨a,b⟩,hp,rfl⟩; exact ⟨b,hp⟩⟩

end Semi

end

end StructureCompetition.RealProjection
