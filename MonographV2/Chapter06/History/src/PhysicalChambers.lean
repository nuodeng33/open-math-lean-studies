import PhysicalUniform
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Polynomial MF25.ChapterSix.Quartic StructureCompetition.RealProjection
open StructureCompetition.SemiGeometry MF25.ChapterSix.FiberCount
noncomputable section
theorem source_slice_semi : Semi (fun x:Upper×Pt=>x.2∈tiltSlice x.1) := by
  let E:=(Upper×Pt)×Data
  have h (i:Fin 50):IsPoly (fun x:E=>x.1.1 i) := ((PMap.proj i).comp (PMap.fst.comp PMap.fst)).scalar
  have k (i:Fin 50):IsPoly (fun x:E=>x.2.1 i) := ((PMap.proj i).comp (PMap.fst.comp PMap.snd)).scalar
  have a:IsPoly (fun x:E=>x.1.2.1) := (PMap.fst.comp (PMap.snd.comp PMap.fst)).scalar
  have b:IsPoly (fun x:E=>x.1.2.2) := (PMap.snd.comp (PMap.snd.comp PMap.fst)).scalar
  have p:IsPoly (fun x:E=>x.2.2.1) := (PMap.fst.comp (PMap.snd.comp PMap.snd)).scalar
  have q:IsPoly (fun x:E=>x.2.2.2.1) := (PMap.fst.comp (PMap.snd.comp (PMap.snd.comp PMap.snd))).scalar
  have c:IsPoly (fun x:E=>x.2.2.2.2) := (PMap.snd.comp (PMap.snd.comp (PMap.snd.comp PMap.snd))).scalar
  have se:Semi (fun x:E=>x.2∈sourceNormals ∧ (∀i,x.1.1 i=x.2.1 i) ∧
      x.2.2.1*x.1.2.1+x.2.2.2.1*x.1.2.2=x.2.2.2.2) :=
    (sourceNormals_semi.preimage PMap.snd).and ((Semi.all_finite fun i=>(h i).eq (k i)).and (((p.mul a).add (q.mul b)).eq c))
  apply se.exists_vector.congr
  rintro ⟨h,v⟩
  rw [raw_closed_iff_source_normal]
  constructor
  · rintro ⟨d,hd,eh,hit⟩
    obtain ⟨s,es,_⟩:=(mem_actualLines d).mp (sourceNormals_subset hd)
    have e:h=d.1:=funext eh
    refine ⟨s,by rwa [e,es],?_⟩
    have ht : d.2.1*v.1+d.2.2.1*v.2=d.2.2.2:=hit
    rw [←es] at ht;exact ht
  · rintro ⟨s,hs,hit⟩
    exact ⟨enc h s,hs,fun _=>rfl,hit⟩
/-- The actual complementary low-plane chambers are uniformly finite over every
physical high vector. No universal claim that real inverse parameters are bounded. -/
theorem uniform_physical_plane_chambers : ∃ N:ℕ,∀h:Upper,
    Finite (ConnectedComponents ((tiltSlice h)ᶜ : Set Pt)) ∧ Nat.card (ConnectedComponents ((tiltSlice h)ᶜ : Set Pt))≤N := by
  let S : Set (Upper×Pt):={x|x.2 ∉ tiltSlice x.1}
  exact uniform_fiber_component_bound S source_slice_semi.neg
#print axioms source_slice_semi
#print axioms uniform_physical_plane_chambers
end
end MF25.ChapterSix.HistoryJets.Oriented
