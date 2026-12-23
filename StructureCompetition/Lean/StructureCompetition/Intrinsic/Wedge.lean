module

public import StructureCompetition.Intrinsic.StepGraphs

/-! Each marked copy is cut out by a single distance tag in the ambient product. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open RealProjection SemiGeometry
noncomputable section

theorem sector_semi (n r : ℕ) (i : Fin r) :
    Semi (fun y => y ∈ sectorCone n r i) := by
  have hx : IsPoly (fun y : V (n+2) => y 0) := poly_coord 0
  have hu : IsPoly (fun y : V (n+2) => lastCoord y) := poly_coord (Fin.last (n+1))
  unfold sectorCone
  split
  · exact ((IsPoly.const 0).le hu).and
      ((((IsPoly.const _).mul hx).le ((IsPoly.const _).mul hu)).and
        (((IsPoly.const _).mul hu).le ((IsPoly.const _).mul hx)))
  exact hu.le (IsPoly.const 0)

theorem sector_base_semi (n r : ℕ) (i : Fin r) :
    Semi (fun y => y ∈ sectorBase n r i) :=
  (sector_semi n r i).or
    ((balls_euclidean (n+2)).le PMap.id (PMap.const 0) (IsPoly.const (1/3)))

theorem copy_semi (n r : ℕ) (i : Fin r) :
    Semi (fun w => w ∈ sharpCopy n r i) := by
  let A := SharpAmbient n r × ℝ
  have hx : PMap (fun w : A => w.1.1) := PMap.fst.comp PMap.fst
  have hw : PMap (fun w : A => w.1.2.1) := PMap.fst.comp (PMap.snd.comp PMap.fst)
  have hz : PMap (fun w : A => w.1.2.2) := PMap.snd.comp (PMap.snd.comp PMap.fst)
  have ht : IsPoly (fun w : A => w.2) := PMap.snd.scalar
  have hb := (balls_euclidean (n+2)).prod (balls_aux (n+2))
  have h₁ := ((step_semi (n+1)).preimage (hx.prod hw)).and ((sector_base_semi n r i).preimage hx)
  have h₂ := hb.graph (hx.prod hw) (PMap.const (stepAMark (n+1))) ht
  have h₃ := semi_eq (PMap.smul ht (PMap.const (Pi.single i (1:ℝ)))) hz
  refine (h₁.and (h₂.and h₃)).exists_vector.congr ?_
  rintro ⟨x,w,z⟩
  dsimp only
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨(x,w),h,rfl⟩
  rintro ⟨⟨a,b⟩,h,e⟩
  unfold sharpEmbed at e
  obtain ⟨rfl,h'⟩ := Prod.mk.inj e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
  exact ⟨_,h,rfl,rfl⟩

theorem sharp_semi (n r : ℕ) : Semi (fun w => w ∈ sharpSpace n r) :=
  (Semi.some_finite (p := fun i w => w ∈ sharpCopy n r i) (copy_semi n r)).congr
    (fun _ => Set.mem_iUnion.symm)

end
end StructureCompetition.Intrinsic
