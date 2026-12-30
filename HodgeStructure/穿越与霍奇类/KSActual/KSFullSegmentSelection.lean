import KSFullSegmentSplit

namespace KSSegment
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSite (Sheaves)
open KSConvey (Ambient)
open KSDeck (V)
open KSProbe (inspect seen)
open scoped KSProbe KSSite
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {A B C : Ambient} {s : Fin 6} {p : V}

variable (a : Split A I) (b : Split B J) {i : I} {j : J} {d : ℤ}

theorem active (h : concentrated a s p i) :
    (inspect s p).map (a.proj i ≫ a.inc i)=𝟙 _ := by
  classical
  have u := congrArg (inspect s p).map a.full
  rw [Functor.map_sum,CategoryTheory.Functor.map_id,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at u
  · exact u
  intro j _ v
  rw [Functor.map_comp,(h j v).eq_of_src ((inspect s p).map (a.inc j)) 0,CategoryTheory.Limits.comp_zero]

theorem shiftedIdentity {f : B ⟶ B} (h : (inspect s p).map f=𝟙 _) (d : ℤ) :
    (inspect s p).map (f⟦d⟧')=𝟙 _ := by
  let F := inspect s p
  have u := (F.commShiftIso d).hom.naturality f
  rw [Functor.comp_map,Functor.comp_map,h,CategoryTheory.Functor.map_id] at u
  rw [←cancel_mono (F.commShiftIso d |>.hom.app _),Category.id_comp]
  exact u.trans (Category.comp_id _)

def part (f : ShiftedHom A B d) (i : I) (j : J) : ShiftedHom (a.obj i) (b.obj j) d :=
  a.inc i ≫ f ≫ (b.proj j)⟦d⟧'

theorem restored (f : ShiftedHom A B d) (x : concentrated a s p i) (y : concentrated b s p j) :
    (inspect s p).map (a.proj i ≫ part a b f i j ≫ (b.inc j)⟦d⟧')=(inspect s p).map f := by
  rw [part,Category.assoc,Category.assoc,←Functor.map_comp,←Category.assoc,Functor.map_comp,
    active a x,Category.id_comp,Functor.map_comp,shiftedIdentity (active b y),Category.comp_id]

theorem seenIff (f : ShiftedHom A B d) (x : concentrated a s p i) (y : concentrated b s p j) :
    seen s p (part a b f i j) ↔ seen s p f := by
  unfold seen
  constructor
  · intro r e
    exact r (by rw [part,Functor.map_comp,Functor.map_comp,e,CategoryTheory.Limits.zero_comp,CategoryTheory.Limits.comp_zero])
  intro r e
  exact r (by rw [←restored a b f x y,Functor.map_comp,Functor.map_comp,e,CategoryTheory.Limits.zero_comp,
    CategoryTheory.Limits.comp_zero])

end
end KSSegment