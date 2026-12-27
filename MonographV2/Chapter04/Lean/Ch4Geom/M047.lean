module
public import Ch4Geom.M046
public import Ch4Geom.M037
public import Ch4Geom.M035

-- Source DropUnion.AActualHalfReadback
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
lemma aHalf_same_prefix (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) :
    bCenteredPrefix (aHalfNorm u v k τ)=bCenteredPrefix u := rfl

theorem aHalf_prefix_readback (u:Fin 25→ℝ) (v k:Fin 5→ℝ) :
    prefixCoords (acProjectorPrefixCoords .square16 (aHalfProj u v k 0))=bCenteredPrefix u := by
  let l:=𝓝[Set.Ioi (0:ℝ)] 0
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  have ht : Tendsto (aHalfProj u v k) l (𝓝 (aHalfProj u v k 0)) :=
    (continuous_aHalfProj u v k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hP := (acProjectorPrefixCoords_continuousAt .square16 (aHalfProj_pivot u v k 0)).tendsto.comp ht
  have hEq : ∀ᶠ τ in l, acProjectorPrefixCoords .square16 (aHalfProj u v k τ)=
      acProjectorPrefixCoords .square16 (normProj25 .square16 u) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [aHalfProj_eq_actual_norm u v k hτ]
    apply prefixCoords_injective
    rw [acCanonicalPrefix_actual,acCanonicalPrefix_actual,aHalf_same_prefix]
  have h := tendsto_nhds_unique hP (tendsto_const_nhds.congr' (EventuallyEq.symm hEq))
  rw [h,acCanonicalPrefix_actual]

theorem aHalf_fifth_AB_readback (u:Fin 25→ℝ) (v k:Fin 5→ℝ) :
    aProjectorFifthRead (aHalfProj u v k 0) 0=aShiftA u ∧
    aProjectorFifthRead (aHalfProj u v k 0) 1=aShiftB u := by
  let l:=𝓝[Set.Ioi (0:ℝ)] 0
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  have ht : Tendsto (aHalfProj u v k) l (𝓝 (aHalfProj u v k 0)) :=
    (continuous_aHalfProj u v k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let P0:=aHalfProj u v k 0
  have hd:=aHalfProj_pivot u v k 0
  have hM : ContinuousAt aProjectorFifthVec P0 :=
    bShift_continuousAt (acProjectorCenter .square16) (fun Q=>acCanonicalBasis .square16 Q 6)
      (acProjectorCenter_continuousAt _ hd) (acCanonicalRow_continuousAt _ hd 6)
  have hInput : ContinuousAt aProjectorFifthInput P0 :=
    (acProjectorPrefixCoords_continuousAt .square16 hd).prodMk hM
  have hA : ContinuousAt (fun P:Mat33=>aProjectorFifthRead P 0) P0 :=
    aVecReadA_cont.continuousAt.comp hInput
  have hB : ContinuousAt (fun P:Mat33=>aProjectorFifthRead P 1) P0 :=
    aVecReadB_cont.continuousAt.comp hInput
  have hEq : ∀ᶠ τ in l, aProjectorFifthRead (aHalfProj u v k τ) 0=aShiftA u ∧
      aProjectorFifthRead (aHalfProj u v k τ) 1=aShiftB u := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [aHalfProj_eq_actual_norm u v k hτ]
    exact aProjectorFifth_AB_actual _
  exact ⟨tendsto_nhds_unique (hA.tendsto.comp ht)
    (tendsto_const_nhds.congr' (EventuallyEq.symm (hEq.mono fun _ h=>h.1))),
    tendsto_nhds_unique (hB.tendsto.comp ht)
    (tendsto_const_nhds.congr' (EventuallyEq.symm (hEq.mono fun _ h=>h.2)))⟩

theorem aHalf_fifth_readback (u:Fin 25→ℝ) (v k:Fin 5→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0) :
    aProjectorFifthRead (aHalfProj u v k 0)=
      ![aShiftA u,aShiftB u,aShiftOmega u,aShiftPQ u,aShiftPS u,aShiftPX u] := by
  let l:=𝓝[Set.Ioi (0:ℝ)] 0
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  have ht : Tendsto (aHalfProj u v k) l (𝓝 (aHalfProj u v k 0)) :=
    (continuous_aHalfProj u v k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hP:=aHalf_prefix_readback u v k
  have hAB:=aHalf_fifth_AB_readback u v k
  have hg:=aProjectorRead_guards (aHalfProj u v k 0) (by dsimp only; rw [hP,hAB.1,hAB.2];exact ⟨hω,hD⟩)
  have hv:= (aProjectorFifthRead_contAt (aHalfProj_pivot u v k 0) hg.1 hg.2).tendsto.comp ht
  have hEq : ∀ᶠ τ in l, aProjectorFifthRead (aHalfProj u v k τ)=
      ![aShiftA u,aShiftB u,aShiftOmega u,aShiftPQ u,aShiftPS u,aShiftPX u] := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [aHalfProj_eq_actual_norm u v k hτ]
    exact aProjectorFifth_actual _ hω hD
  exact tendsto_nhds_unique hv (tendsto_const_nhds.congr' (EventuallyEq.symm hEq))

#print axioms aHalf_prefix_readback
#print axioms aHalf_fifth_readback
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
