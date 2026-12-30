import KSFullHolInversion

namespace KSHol
open KSSeed KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

def frame (x : Surface) := localZ x x
def twistIndex (x : Surface) := offset (-(frame (-x)))

theorem charge (x : Surface) :
    displacement (twistIndex x) = frame (-x)+frame x := by
  rw [twistIndex,offsetVal,map_neg,show quotient (frame (-x)) = -x from canon _,neg_neg]
  unfold frame
  abel

theorem negativeCharge (x : Surface) : twistIndex (-x) = twistIndex x := by
  apply displacementInjective
  rw [charge,charge,neg_neg,add_comm]

theorem localFrame (i : Surface) :
    ∀ᶠ x in 𝓝 i, x ∈ (P.chart i).source ∧
      -x ∈ (P.chart (-i)).source ∧
      localZ i x = -(localZ (-i) (-x)) + displacement (twistIndex i) := by
  have e := chartAnalytic (-i) (P.source _)
  have p : ContMDiffAt 𝓘(ℂ,P.Space) 𝓘(ℂ,Pair) ω (fun x => localZ (-i) (-x)) i :=
    e.comp i (P.negAnalytic i)
  have a := p.continuousAt.neg
  filter_upwards [(P.chart i).open_source.mem_nhds (P.source i),
    continuous_neg.continuousAt.eventually ((P.chart (-i)).open_source.eventually_mem
      (P.source (-i))),a.eventually (chartNear (-(frame (-i))))] with x h k r
  change -x ∈ (P.chart (-i)).source at k
  change localZ (quotient (-(frame (-i)))) (quotient (-(localZ (-i) (-x)))) = _ at r
  rw [map_neg,map_neg,show quotient (frame (-i)) = -i from canon _,projects k,neg_neg,neg_neg] at r
  exact ⟨h,k,r⟩

theorem shiftIdentity (i x : Surface)
    (p : x ∈ (P.chart i).source) (q : -x ∈ (P.chart (-i)).source)
    (e : localZ i x = -(localZ (-i) (-x)) + displacement (twistIndex i)) :
    shift x i x + twistIndex x - shift (-i) (-x) (-x) = twistIndex i := by
  apply displacementInjective
  have d (a b : Period) : displacement (a-b) = displacement a - displacement b := by
    rw [eq_sub_iff_add_eq,←displace,sub_add_cancel]
  rw [d,displace,charge,KSSeed.trans (show x ∈ overlap x i from ⟨P.source _,p⟩),
      KSSeed.trans (show -x ∈ overlap (-i) (-x) from ⟨q,P.source _⟩),e]
  unfold frame
  abel

end
end KSHol