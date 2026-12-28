import GapPresence
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Set Finset
noncomputable section
open Classical
attribute [local irreducible] orderedHeight
def strictGap (f:Fin 35→circleSet 1→ℝ)(j:Fin 34):Set (circleSet 1) :=
  {x | orderedHeight f (lowerIndex j) x < orderedHeight f (upperIndex j) x}
theorem gap_circle_cc (f:Fin 35→circleSet 1→ℝ)(j:Fin 34)
    (hf:(gapHoles f j).Finite)(hp:(gapHoles f j).Nonempty):
    Nat.card (ConnectedComponents (strictGap f j)) = (gapHoles f j).ncard :=by
  let S:=hf.toFinset
  have m(x:circleSet 1):x∈S ↔ x∈gapHoles f j:=hf.mem_toFinset
  have e:strictGap f j={x:circleSet 1 | x∉S}:=by
    ext x
    change orderedHeight f (lowerIndex j) x < orderedHeight f (upperIndex j) x ↔ x∉S
    rw[m]
    exact (lt_iff_le_and_ne.trans (and_iff_right (orderedHeight_mono f x (show lowerIndex j≤upperIndex j by change j.val≤j.val+1;omega))))
  have nn:S.Nonempty:=by obtain ⟨z,hz⟩:=hp;exact ⟨z,(m z).mpr hz⟩
  rw[e,Set.ncard_eq_toFinset_card _ hf]
  exact real_circle_cut_count (X := circleSet 1) 1 (by norm_num) (Homeomorph.refl _) S nn
#print axioms gap_circle_cc
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
