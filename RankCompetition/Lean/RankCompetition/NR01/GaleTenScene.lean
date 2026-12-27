module

public import RankCompetition.NR01.ShadowCircle

/-!
# Marking an affine perturbation of a ten-label slice
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

abbrev Label := Fin 10
abbrev Face := Finset Label
abbrev Family := Finset Face
abbrev Ambient := Label → ℝ

/-- A translated slice retains actual nonnegative representatives of the roots.
The directions stay fixed, even if a represented vertex has extra zeros. -/
structure Scene (n : ℕ) [NeZero n] where
  p : Pair n 10
  c : Ambient
  pos : ∀ i, 0 < c i
  generic : Generic p.dir c
  dim : finrank ℝ p.dir = 5
  large : 39 ≤ n
  mark : Fin n ↪ Points p.dir c
  old : Points p.dir c → Ambient
  feasible : ∀ x, Feasible p.dir p.base (old x)
  retain : ∀ x, active x.val ⊆ active (old x)
  law : ∀ j, p.project (old (mark j)) = root j

variable {n : ℕ} [NeZero n]

theorem scene (hn : 39 ≤ n) (h : Factors (slack n) 10) : Nonempty (Scene n) := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨r⟩ := Pair.of_factors h3 h
  obtain ⟨p,hd⟩ := r.smaller h3
  obtain ⟨c,hc,hp,hpres⟩ := exists_generic p.dir p.base p.base_pos
  obtain ⟨f,hf⟩ := hpres.embedding hc hp
  obtain ⟨e,he⟩ := p.representatives h3
  have hdim : finrank ℝ p.dir = 5 := by
    have hu := Fintype.card_le_of_embedding (e.trans f)
    rw [Fintype.card_fin] at hu
    by_contra hne
    have := hc.ten_low (p.no_ray h3) (Fintype.card_fin 10) (by omega)
    omega
  choose v hv using fun x : Points p.dir c => hpres.specialize hc x.property
  refine ⟨⟨p,c,hp,hc,hdim,hn,e.trans f,fun x => (v x).val,fun x => (v x).property.1,hv,?_⟩⟩
  intro j
  have eq : (v (f (e j))).val = (e j).val := by
    apply (f (e j)).property.2.unique (v (f (e j))).property.1.1 (e j).property.1.1
    exact fun i hi => (mem_active.mp (hv _ hi)).trans (mem_active.mp (hf _ hi)).symm
  exact (congrArg p.project eq).trans (he j)

namespace Scene

variable (C : Scene n)

abbrev Pt := Points C.p.dir C.c

include C in
theorem three : 3 ≤ n := (by decide : 3 ≤ 39).trans C.large

theorem no_ray : NoRay C.p.dir := C.p.no_ray C.three

theorem basis (x : C.Pt) : BasisSet C.p.dir (active x.val) := C.generic.basis x.property

theorem five (x : C.Pt) : (active x.val).card = 5 := (C.basis x).card.trans C.dim

theorem enough : n ≤ Fintype.card C.Pt := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding C.mark

def marked : Finset C.Pt := univ.image C.mark

def tag (x : C.Pt) := Function.invFun C.mark x

theorem tag_mark (j : Fin n) : C.tag (C.mark j) = j :=
  Function.leftInverse_invFun C.mark.injective j

theorem marked_mark (j : Fin n) : C.mark j ∈ C.marked :=
  mem_image_of_mem _ (mem_univ _)

theorem mark_tag {x : C.Pt} (h : x ∈ C.marked) : C.mark (C.tag x) = x := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  rw [C.tag_mark]

theorem eq_root {x : C.Pt} (h : x ∈ C.marked) : C.p.project (C.old x) = root (C.tag x) := by
  have he := C.law (C.tag x)
  rwa [C.mark_tag h] at he

theorem tag_inj : Set.InjOn C.tag (↑C.marked : Set C.Pt) := by
  intro x hx y hy e
  exact (C.mark_tag hx).symm.trans ((congrArg C.mark e).trans (C.mark_tag hy))

theorem mark_card : C.marked.card = n := by
  rw [marked,card_image_of_injective _ C.mark.injective,card_univ,Fintype.card_fin]

theorem old_mem (x : C.Pt) : C.old x ∈ C.p.space :=
  ((C.p.normalized C.three _).mp (C.feasible x).1).1

theorem old_mass (x : C.Pt) : C.p.mass (C.old x) = 1 :=
  ((C.p.normalized C.three _).mp (C.feasible x).1).2

theorem old_image {x : C.Pt} (h : x ∈ C.marked) :
    C.p.image (C.old x) = column (C.tag x) := by
  have he : point n (C.p.image (C.old x)) = root (C.tag x) := C.eq_root h
  have hm : mass n (C.p.image (C.old x)) = 1 := C.old_mass x
  ext i
  rw [coordinates C.three (C.p.image_mem (C.old_mem x)) i,
    coordinates C.three (column_mem _) i,he,hm,mass_column C.three,point_column C.three]

end Scene

end RankCompetition.NR01.Odd.Ten
