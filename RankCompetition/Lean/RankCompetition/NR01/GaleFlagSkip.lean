module

public import RankCompetition.NR01.GaleFlagThree
public import RankCompetition.NR01.GaleFlagRectangle

/-!
# The obstruction with two gaps of length three
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace TwentySix

open Gon

variable {a b i j : Fin 26}

variable {p : Pair 26 9} {X Y : Fin 26 → Finset (Fin 9)}

def Skip (X Y : Fin 26 → Finset (Fin 9)) : Prop :=
  ∃ a b, SingleRect (X a) (X (a+1+1+1)) (Y b) (Y (b+1+1+1))

theorem Skip.transpose (h : Skip X Y) : Skip Y X := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨b,a,e.transpose⟩

theorem forbidden {f g : Fin 26 → Fin 26}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hx : ∀ i, Labeled p (f i) (X i)) (hy : ∀ j, Labeled p.flip (g j) (Y j))
    (he : ∀ i, Disjoint (X i) (Y i)) (he' : ∀ i, Disjoint (X (i+1)) (Y i)) :
    ¬ Skip X Y := by
  rintro ⟨a,b,h⟩
  exact skip_minor hf hg (fun i => labeled_zero p (hx i) (hy i) (he i))
    (fun i => labeled_zero p (hx _) (hy i) (he' i)) a b
    (h.flat (hx a) (hx _) (hy b) (hy _))

theorem forbidden_of_marks {f g : Fin 26 ↪ Fin 26}
    (hx : ∀ i, Labeled p i (X (f i))) (hy : ∀ j, Labeled p.flip j (Y (g j)))
    (he : ∀ i, Disjoint (X i) (Y i)) (he' : ∀ i, Disjoint (X (i+1)) (Y i)) :
    ¬ Skip X Y := by
  let F := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
  let H := Equiv.ofBijective g (Finite.injective_iff_bijective.mp g.injective)
  apply forbidden (p:=p) F.symm.injective H.symm.injective _ _ he he'
  · intro i
    have ht : Labeled p (F.symm i) (X (F (F.symm i))) := hx _
    rwa [F.apply_symm_apply] at ht
  intro i
  have ht : Labeled p.flip (H.symm i) (Y (H (H.symm i))) := hy _
  rwa [H.apply_symm_apply] at ht


end TwentySix

end RankCompetition.NR01.Gale.Flag
