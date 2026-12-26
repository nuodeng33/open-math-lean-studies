module

public import StructureCompetition.SemiGeometry.Strips

/-! Quantified descriptions of the two endpoints of a vertical section. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {S : Set (E × ℝ)}

def Lower (S : Set (E × ℝ)) (z : E × ℝ) := ∀ t, (z.1,t) ∈ S → z.2 ≤ t

def Upper (S : Set (E × ℝ)) (z : E × ℝ) := ∀ t, (z.1,t) ∈ S → t ≤ z.2

lemma semi_lower (h : Semi (fun z => z ∈ S)) : Semi (Lower S) := by
  have h' : Semi (fun z : (E × ℝ) × ℝ => (z.1.1,z.2) ∈ S → z.1.2 ≤ z.2) :=
    (h.preimage ((PMap.fst.comp (PMap.fst (E := E × ℝ))).prod PMap.snd)).imp
      ((PMap.snd.comp PMap.fst).scalar.le PMap.snd.scalar)
  exact h'.forall_real

lemma semi_upper (h : Semi (fun z => z ∈ S)) : Semi (Upper S) := by
  have h' : Semi (fun z : (E × ℝ) × ℝ => (z.1.1,z.2) ∈ S → z.2 ≤ z.1.2) :=
    (h.preimage ((PMap.fst.comp (PMap.fst (E := E × ℝ))).prod PMap.snd)).imp
      (PMap.snd.scalar.le (PMap.snd.comp PMap.fst).scalar)
  exact h'.forall_real

theorem semi_glb (h : Semi (fun z => z ∈ S)) :
    Semi (fun z : E × ℝ => IsGLB (Above S z.1) z.2) := by
  have ht : Semi (fun z : (E × ℝ) × ℝ => Lower S (z.1.1,z.2) → z.2 ≤ z.1.2) :=
    ((semi_lower h).preimage ((PMap.fst.comp (PMap.fst (E := E × ℝ))).prod PMap.snd)).imp
      (PMap.snd.scalar.le (PMap.snd.comp PMap.fst).scalar)
  refine ((semi_lower h).and ht.forall_real).congr ?_
  intro z
  exact ⟨fun ⟨a,b⟩ => ⟨fun _ => a _,fun _ h' => b _ (fun _ => @h' _)⟩,
    fun ⟨a,b⟩ => ⟨fun _ => @a _,fun _ h' => b (fun _ => h' _)⟩⟩

theorem semi_lub (h : Semi (fun z => z ∈ S)) :
    Semi (fun z : E × ℝ => IsLUB (Above S z.1) z.2) := by
  have ht : Semi (fun z : (E × ℝ) × ℝ => Upper S (z.1.1,z.2) → z.1.2 ≤ z.2) :=
    ((semi_upper h).preimage ((PMap.fst.comp (PMap.fst (E := E × ℝ))).prod PMap.snd)).imp
      ((PMap.snd.comp PMap.fst).scalar.le PMap.snd.scalar)
  refine ((semi_upper h).and ht.forall_real).congr ?_
  intro z
  exact ⟨fun ⟨a,b⟩ => ⟨fun _ => a _,fun _ h' => b _ (fun _ => @h' _)⟩,
    fun ⟨a,b⟩ => ⟨fun _ => @a _,fun _ h' => b (fun _ => h' _)⟩⟩

end

end StructureCompetition.SemiGeometry
