import EulerSpace481
import EulerCylinder481

/-! Straight interpolation in the actual perpendicular fibers. It agrees
with the prescribed vector throughout the cylinder over the drop locus. -/
namespace MultiplicationBudget.DropUnion.Twisted481.Euler.RelativeSection
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

variable (s t : RelativeSection)

def line (y : unitInterval × Plane) : E32 :=
  (1-(y.1:ℝ)) • s.value y.2 + (y.1:ℝ) • t.value y.2

theorem line_perp (y : unitInterval × Plane) :
    matVec33 y.2.val (line s t y) = 0 := by
  rw [←matVec33Lin_apply,line,map_add,map_smul,map_smul,matVec33Lin_apply,
    matVec33Lin_apply,s.perp,t.perp,smul_zero,smul_zero,add_zero]

theorem line_on_drop (y : unitInterval × Plane) (hy : y.2 ∈ lowerDrop) :
    line s t y = e32 := by
  rw [line,s.fixed _ hy,t.fixed _ hy,←add_smul,sub_add_cancel,one_smul]

def totalLine : TopCat.of (unitInterval × Plane) ⟶ TopCat.of Total :=
  TopCat.ofHom ⟨fun y => ⟨(y.2,line s t y),line_perp s t y⟩,
    (continuous_snd.prodMk (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (s.cont.comp continuous_snd)).add ((continuous_subtypeVal.comp continuous_fst).smul
        (t.cont.comp continuous_snd)))).subtype_mk _⟩

def sheetLine : TopCat.of (unitInterval × SheetSpace) ⟶ TopCat.of OrientedTotal :=
  TopCat.ofHom ⟨fun y => ⟨(totalLine s t (cylProj y),y.2),rfl⟩,
    (((totalLine s t).hom.continuous.comp cylProj.hom.continuous).prodMk continuous_snd).subtype_mk _⟩

def paths : cylinder lowerDrop ⟶ TopPair.ofSubset offZero :=
  TopPair.ofSubsetMap (totalLine s t)
    (fun y hy => (line_on_drop s t y hy).trans_ne top_nonzero)

def orientedPaths : cylinder upperDrop ⟶ TopPair.ofSubset orientedOff :=
  TopPair.ofSubsetMap (sheetLine s t)
    (fun y hy => (line_on_drop s t (cylProj y) hy).trans_ne top_nonzero)

def along : signComplex cylCover ⟶ signComplex overTotal :=
  induced cylCover overTotal (orientedPaths s t) (paths s t) rfl

theorem at_end (i : unitInterval) (v : RelativeSection)
    (hv : ∀ x, line s t (i,x) = v.value x) :
    endMap i ≫ along s t = v.onComplex := by
  apply induced_comp coverMap cylCover overTotal
    (enter upperDrop i) (enter lowerDrop i) rfl
    (orientedPaths s t) (paths s t) rfl v.upstairsPair v.downstairs rfl
  unfold enter orientedPaths upstairsPair
  apply TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro w
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (hv (basePlane w)))) rfl)

theorem same_pullback (van : baseVanishing) : s.pullback = t.pullback := by
  have e0 : endMap 0 ≫ along s t = s.onComplex := at_end s t 0 s (fun x => by simp [line])
  have e1 : endMap 1 ≫ along s t = t.onComplex := at_end s t 1 t (fun x => by simp [line])
  unfold pullback
  rw [←e0,←e1,homologyMap_comp,homologyMap_comp,twisted_ends van]

#print axioms at_end
#print axioms same_pullback
end
end MultiplicationBudget.DropUnion.Twisted481.Euler.RelativeSection
