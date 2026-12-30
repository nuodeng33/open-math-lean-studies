import KSFullPatchHyperplanes

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

theorem displace (b : Bool) (k : Fin 6) (p : D) (z : V) :
    split k (onBase b (sectionAt b k p z)) =
      split k (onBase b p) + Atlas.project (arrange z) := by
  have r (x : W) : split k (Atlas.project x) = Atlas.project (split k x) :=
    natural k quotient x
  rw [sectionAt,descends,onBase,r,r,plus,additive,reverse,right,splitGlue]
  exact funext fun i => map_add quotient _ _

theorem firstCut (b : Bool) (k : Fin 6) (p : D) (h : (tuple (onBase b p)).meets k) (z : V) :
    (tuple (onBase b (sectionAt b k p z))).h (KSLocal.Chart.crossing k).1 =
      quotient (z 2,z 3) := by
  rw [←first,displace,Pi.add_apply,((onCrossing k _).mp h).1,zero_add]
  rfl

theorem secondCut (b : Bool) (k : Fin 6) (p : D) (h : (tuple (onBase b p)).meets k) (z : V) :
    (tuple (onBase b (sectionAt b k p z))).h (KSLocal.Chart.crossing k).2 =
      quotient (z 0,z 1) := by
  rw [←second,displace,Pi.add_apply,((onCrossing k _).mp h).2,zero_add]
  rfl

theorem nearZero (i j : KSGerm.I) :
    ∀ᶠ z : V in 𝓝 0, quotient (z i,z j) = 0 ↔ z i = 0 ∧ z j = 0 := by
  have h : Tendsto (fun z : V => (z i,z j)) (𝓝 0) (𝓝 (0:Pair)) :=
    ((continuous_apply i).prodMk (continuous_apply j)).continuousAt.tendsto
  filter_upwards [h.eventually (Atlas.fixedNearby 0)] with z p
  constructor
  · intro e
    have r := p (e.trans (map_zero quotient).symm)
    exact ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩
  rintro ⟨a,b⟩
  rw [a,b]
  exact map_zero quotient

theorem normalForm (b : Bool) (k : Fin 6) (p : D) (h : (tuple (onBase b p)).meets k) :
    ∀ᶠ z : V in 𝓝 0,
      (sectionAt b k p z ∈ Atlas.levelSet (vertex b (single (KSLocal.Chart.crossing k).1)) ↔
        z 2 = 0 ∧ z 3 = 0) ∧
      (sectionAt b k p z ∈ Atlas.levelSet (vertex b (single (KSLocal.Chart.crossing k).2)) ↔
        z 0 = 0 ∧ z 1 = 0) := by
  filter_upwards [nearZero 2 3,nearZero 0 1] with z u v
  rw [criterion,criterion,firstCut _ _ _ h,secondCut _ _ _ h]
  exact ⟨u,v⟩

end
end KSPatch