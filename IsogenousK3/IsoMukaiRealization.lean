import IsoMukaiProducts
import IsoMukaiUntwist

noncomputable section

namespace IsoMukai.BField

variable {S T ι κ : Type*} [TopologicalSpace S] [TopologicalSpace T]
  {U : Cover S ι} {V : Cover T κ} (β : BField V)
  [Fintype κ] (ρ : PartitionOfUnity κ T) (hρ : ρ.IsSubordinate V.U)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  (P : Twisted (β.alpha.last U) D)

/-- Topological realization using a trivializing cochain from the last
surface only. This permits simultaneous pullback along both projections. -/
def kernelCore : VectorBundleCore ℂ (S × T) D (ι × κ) where
  baseSet := (U.prod V).U
  isOpen_baseSet := (U.prod V).isOpen
  indexAt := (U.prod V).indexAt
  mem_baseSet_at := (U.prod V).mem
  coordChange i j x := β.weight ρ i.2 j.2 x.2 • P.T i j x
  coordChange_self i x hx v := by rw [β.weight_self, one_smul, P.self i x hx]
  continuousOn_coordChange i j :=
    ((β.weight_cont ρ i.2 j.2).comp continuous_snd).continuousOn.smul (P.cont i j)
  coordChange_comp i j k x hx v := by
    change β.weight ρ j.2 k.2 x.2 • P.T j k x (β.weight ρ i.2 j.2 x.2 • P.T i j x v) =
      β.weight ρ i.2 k.2 x.2 • P.T i k x v
    rw [map_smul, P.comp i j k x hx, smul_smul, smul_smul]
    have h := β.weight_comp ρ hρ i.2 j.2 k.2 (x := x.2)
      ⟨⟨hx.1.1.2,hx.1.2.2⟩,hx.2.2⟩
    exact congrArg (fun a => a • P.T i k x v) h

def restrictAt (o : S) : Twisted β.alpha D :=
  P.pull (continuous_const.prodMk continuous_id) {
    index := fun i => (U.indexAt o,i)
    maps := fun _ _ h => ⟨U.mem o,h⟩
    value := fun _ _ _ _ _ => rfl }

theorem restriction (o : S) (i j : κ) (z : T) :
    (β.ordinary ρ hρ (β.restrictAt P o)).coordChange i j z =
      (β.kernelCore ρ hρ P).coordChange (U.indexAt o,i) (U.indexAt o,j) (o,z) := rfl

theorem ordinary_pair (o : S) (i j : ι × κ) (x : S × T) (L : D →L[ℂ] D) (v : D) :
    (β.kernelCore ρ hρ P).coordChange i j x
      (L ((β.ordinary ρ hρ (β.restrictAt P o)).coordChange j.2 i.2 x.2 v)) =
        (pairCore P o).coordChange i j x L v := by
  change β.weight ρ i.2 j.2 x.2 • P.T i j x
    (L (β.weight ρ j.2 i.2 x.2 • (β.restrictAt P o).T j.2 i.2 x.2 v)) = _
  rw [map_smul, map_smul, smul_smul, β.weight_reverse, one_smul]
  rfl

theorem ordinary_triple (i j : ι × ι × κ) (x : S × S × T) (L : D →L[ℂ] D) (v : D) :
    (β.kernelCore ρ hρ P).coordChange (i.1,i.2.2) (j.1,j.2.2) (p13 x)
      (L ((β.kernelCore ρ hρ P).coordChange j.2 i.2 (p23 x) v)) =
        (tripleCore P).coordChange i j x L v := by
  change β.weight ρ i.2.2 j.2.2 x.2.2 • P.T (i.1,i.2.2) (j.1,j.2.2) (p13 x)
    (L (β.weight ρ j.2.2 i.2.2 x.2.2 • P.T j.2 i.2 (p23 x) v)) = _
  rw [map_smul, map_smul, smul_smul, β.weight_reverse, one_smul]
  rfl

end IsoMukai.BField
