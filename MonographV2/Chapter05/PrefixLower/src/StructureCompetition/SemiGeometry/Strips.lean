module

public import StructureCompetition.SemiGeometry.Cover

/-! One-dimensional fibers of derivative sign cells are intervals and vary openly. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

def Above {E F : Type*} (S : Set (E × F)) (x : E) := {y | (x,y) ∈ S}

def OpenFibers {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (S : Set (E × F)) :=
  ∀ x t, (x,t) ∈ S → ∀ V ∈ 𝓝 t, ∀ᶠ y in 𝓝 x, ∀ b, (y,b) ∈ S → ∃ a ∈ V, (y,a) ∈ S

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Strip (S : Set (E × ℝ)) :=
  Semi (fun z => z ∈ S) ∧ OpenFibers S ∧ ∀ x, OrdConnected (Above S x)

def signs (B : Finset (Param E)) (z : E × ℝ) := {u : E × ℝ |
  Match B (point z.1) z.2 (point u.1) u.2}

variable {B : Finset (Param E)}

omit [FiniteDimensional ℝ E] in
lemma semi_signs (B : Finset (Param E)) (z : E × ℝ) :
    Semi (fun u => u ∈ signs B z) :=
  Semi.all_finset B (p := fun q (u : E × ℝ) =>
    SameSign (value (point z.1) z.2 q) (value (point u.1) u.2 q))
    (fun q _ => same_semi (poly_value q) _)

theorem signs_strip (hf : Full B) (z : E × ℝ) : Strip (signs B z) := by
  refine ⟨semi_signs _ _,?_,?_⟩
  · intro x t hx V hv
    change Match B (point z.1) z.2 (point x) t at hx
    filter_upwards [moves hf x t V hv] with y hy
    intro b hb
    obtain ⟨a,ha,ha'⟩ := hy b (hx.symm.trans hb)
    exact ⟨a,ha,hx.trans ha'⟩
  intro x
  refine ⟨?_⟩
  intro a ha b hb t ht
  exact hf.member_segment ha hb (mem_uIcc.mpr (.inl ht))

def label (B : Finset (Param E)) (z : E × ℝ) : (↥B → Bool × Bool) := fun p =>
  (decide (0 < value (point z.1) z.2 p.val),decide (value (point z.1) z.2 p.val < 0))

omit [FiniteDimensional ℝ E] in
lemma label_eq (B : Finset (Param E)) (z u : E × ℝ) :
    label B z = label B u ↔ u ∈ signs B z := by
  constructor
  · intro h p hp
    simpa only [label,Prod.mk.injEq,decide_eq_decide,SameSign] using congrFun h ⟨p,hp⟩
  intro h
  funext p
  simpa only [label,Prod.mk.injEq,decide_eq_decide,SameSign] using h p p.property

theorem strips {S : Set (E × ℝ)} (h : Semi (fun z => z ∈ S)) : Covered Strip S := by
  obtain ⟨A,hA⟩ := h
  choose poly he using (fun q : PolyRing (E × ℝ) =>
    split_polynomial (f := q.val) q.property)
  let B := pad (A.image poly)
  apply Covered.of_labels (label B)
  · intro z _
    have hh : {u | label B z = label B u} = signs B z :=
      Set.ext fun u => label_eq _ z u
    rw [hh]
    exact signs_strip (pad_full _) _
  intro z hz u hu
  refine (hA z u ?_).mp hz
  intro q hq
  have hm := (label_eq B z u).mp hu _ (subset_pad _ (Finset.mem_image_of_mem poly hq))
  rw [he,he] at hm
  exact hm

end

end StructureCompetition.SemiGeometry
