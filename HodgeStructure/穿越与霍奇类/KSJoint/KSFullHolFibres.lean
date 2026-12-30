import KSFullHolCoordinate

namespace KSHol
open KSSeed KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

variable (L : LatticeMap)

def flip (x : Surface) := lift L (twistIndex x) (frame (-x))

theorem twice (x : Surface) : flip L x * flip L (-x) = 1 := by
  rw [flip,flip,negativeCharge,neg_neg]
  exact reflect _ _ _ _ ((charge x).trans (add_comm _ _))

def iso (x : Surface) : L.bundle.Fiber (-x) →L[ℂ] L.bundle.Fiber x :=
  op (flip L x)

theorem square (x : Surface) (v : Column) :
    iso L x (iso L (-x) v) = v := by
  change op (flip L x) (op (flip L (-x)) v) = v
  rw [opEval,opEval,Matrix.mulVec_mulVec,twice,Matrix.one_mulVec]

theorem bijective (x : Surface) : Function.Bijective (iso L x) := by
  have left (v : Column) : op (flip L (-x)) (op (flip L x) v) = v := by
    have h := twice L (-x)
    rw [neg_neg] at h
    rw [opEval,opEval,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  exact ⟨fun _ _ h => (left _).symm.trans ((congrArg (op (flip L (-x))) h).trans (left _)),
         fun v => ⟨_,square L x v⟩⟩

def localOp (i x : Surface) :=
  ContinuousLinearMap.inCoordinates Column L.bundle.Fiber Column L.bundle.Fiber
    (-i) (-x) i x (iso L x)

theorem near (i : Surface) :
    ∀ᶠ x in 𝓝 i, localOp L i x = op (lift L (twistIndex i) (localZ (-i) (-x))) := by
  filter_upwards [localFrame i] with x h
  obtain ⟨p,q,e⟩ := h
  have v : -x ∈ L.bundle.baseSet (L.bundle.indexAt (-i)) := q
  have u : x ∈ L.bundle.baseSet (L.bundle.indexAt i) := p
  have w := shiftIdentity _ _ p q e
  have r : localZ (-i) (-x)+displacement (shift (-i) (-x) (-x)) = frame (-x) := by
    rw [KSSeed.trans (show -x ∈ overlap (-i) (-x) from ⟨q,P.source _⟩),add_sub_cancel]
    rfl
  have t := replace L (twistIndex x) (shift x i x) (shift (-i) (-x) (-x)) (localZ (-i) (-x))
  rw [r,w,charge,show -(frame (-x))+(frame (-x)+frame x)=frame x by abel] at t
  rw [localOp,iso,←t,opMult,opMult]
  apply (L.bundle.inCoordinates_eq L.bundle (op (flip L x)) v u).trans
  rfl

theorem regular (i : Surface) :
    ContMDiffAt 𝓘(ℂ,P.Space) 𝓘(ℂ,FibreMap) ω (localOp L i) i := by
  have a := (chartAnalytic (-i) (P.source _)).comp i (P.negAnalytic i)
  have b := (liftAnalytic L (twistIndex i)).contMDiff.contMDiffAt.comp i a
  exact b.congr_of_eventuallyEq (near L i)

end
end KSHol