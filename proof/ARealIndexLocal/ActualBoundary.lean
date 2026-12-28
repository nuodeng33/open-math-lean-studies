module

public import ARealIndexLocal.BoundaryWindingOps
public import AEndWinding.ActualGradient

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding MultiplicationBudget.ARealIndex
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
set_option maxRecDepth 4096

theorem pair_direction_winding (A B : ℝ → ℝ) (hne : ∀ r,(A r,B r)≠0)
    (hA : Continuous A) (hB : Continuous B) (heA : A 1=A 0) (heB : B 1=B 0) :
    loopWinding (pairLoop (fun t : I => (A t,B t)) ((hA.comp continuous_subtypeVal).prodMk
      (hB.comp continuous_subtypeVal)) (fun t => hne t) (Prod.ext heA heB)) =
    loopWinding (directionLoop A B hne hA hB heA heB) := by
  apply same_map_winding
  intro t
  rfl

theorem rotated_transfer (θ₀ : ℝ) (v w : I → ℝ × ℝ)
    (hc : Continuous w) (hn : ∀ t, w t≠0) (he : w 1=w 0)
    (h : v=rotatedVector θ₀ w) (k : ℤ)
    (hw : loopWinding (rotatedLoop θ₀ w hc hn he)=k) :
    ∃ (hvc : Continuous v) (hvn : ∀ t, v t≠0) (hve : v 1=v 0),
    loopWinding (pairLoop v hvc hvn hve)=k := by
  have hvc : Continuous v := h.symm ▸ rotatedVector_cont θ₀ w hc
  have hvn : ∀ t, v t≠0 := h.symm ▸ rotatedVector_ne θ₀ w hn
  have hve : v 1=v 0 := h.symm ▸ rotatedVector_closed θ₀ w he
  refine ⟨hvc,hvn,hve,?_⟩
  have H : loopWinding (pairLoop v hvc hvn hve)=loopWinding (rotatedLoop θ₀ w hc hn he) := by
    apply same_map_winding
    intro t
    change phase (v t) _=phase (rotatedVector θ₀ w t) _
    congr 1
    exact congrFun h t
  exact H.trans hw

variable (d : Input ℝ)

theorem positive_scaled_large_R (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    ∃ θ₀ R₀ : ℝ, 0<R₀ ∧ ∀ R>R₀,
      0<R ∧ |eta d|<R^2 ∧
      ∀ p q : ℝ, 0<p → 0<q →
        ∃ hne : ∀ r, (p*sphereA d sg (1/R) θ₀ r,q*sphereB d sg (1/R) θ₀ r)≠0,
        ∃ hA : Continuous (fun r => p*sphereA d sg (1/R) θ₀ r),
        ∃ hB : Continuous (fun r => q*sphereB d sg (1/R) θ₀ r),
        ∃ heA : p*sphereA d sg (1/R) θ₀ 1=p*sphereA d sg (1/R) θ₀ 0,
        ∃ heB : q*sphereB d sg (1/R) θ₀ 1=q*sphereB d sg (1/R) θ₀ 0,
          loopWinding (directionLoop _ _ hne hA hB heA heB) = -2 := by
  obtain ⟨θ₀,ε,hε,H⟩ := sphere_positive_scaled_winding d h sg hsg
  let R₀ := max (1+|eta d|) (1/ε)
  have hR₀ : 0<R₀ := lt_of_lt_of_le (by positivity : 0<1/ε) (le_max_right _ _)
  refine ⟨θ₀,R₀,hR₀,?_⟩
  intro R hR
  have hRpos := hR₀.trans hR
  have hbig : |eta d|<R^2 := by
    have hh : 1+|eta d|<R := (le_max_left _ _).trans_lt hR
    nlinarith [abs_nonneg (eta d)]
  have hzpos : 0<1/R := one_div_pos.mpr hRpos
  have hzsmall : |1/R|<ε := by
    rw [abs_of_pos hzpos]
    apply (div_lt_iff₀ hRpos).mpr
    have hh : 1/ε<R := (le_max_right _ _).trans_lt hR
    nlinarith [(div_lt_iff₀ hε).mp hh]
  have hz := inverse_near d R hRpos hbig
  refine ⟨hRpos,hbig,?_⟩
  intro p q hp hq
  obtain ⟨hne,hw⟩ := H (1/R) hzpos.ne' hzsmall hz p q hp hq
  exact ⟨hne,_,_,_,_,hw⟩

def planarLoopVector (F : (ℝ × ℝ) → ℝ) (r θ₀ : ℝ) (t : I) :=
  planeField F (polar r (θ₀+2*Real.pi*(t:ℝ)))

theorem disk_absolute_winding (h : d.General) (hη : eta d<0) (sg : ℝ) (hsg : sg^2=1) :
    ∃ θ₀ R₀ : ℝ, 0<R₀ ∧ ∀ R>R₀, 0<R ∧ |eta d|<R^2 ∧
      ∃ (hc : Continuous (planarLoopVector (diskPotential d sg) (endρ d R) θ₀))
        (hn : ∀ t, planarLoopVector (diskPotential d sg) (endρ d R) θ₀ t≠0)
        (he : planarLoopVector (diskPotential d sg) (endρ d R) θ₀ 1=
          planarLoopVector (diskPotential d sg) (endρ d R) θ₀ 0),
        loopWinding (pairLoop _ hc hn he) = -1 := by
  obtain ⟨θ₀,R₀,hR₀,H⟩ := positive_scaled_large_R d h sg hsg
  refine ⟨θ₀,R₀,hR₀,?_⟩
  intro R hr
  obtain ⟨hR,hb,HH⟩ := H R hr
  let p := (2*endρ d R/R)*R^3
  let q := (1/endρ d R)*R^4
  have hp0 := endρ_pos d R hb
  have hp : 0<p := by dsimp [p]; positivity
  have hq : 0<q := by dsimp [q]; positivity
  obtain ⟨hne,hA,hB,heA,heB,hw⟩ := HH p q hp hq
  let v : I → ℝ × ℝ := fun t => (p*sphereA d sg (1/R) θ₀ t,q*sphereB d sg (1/R) θ₀ t)
  have hvc : Continuous v := (hA.comp continuous_subtypeVal).prodMk (hB.comp continuous_subtypeVal)
  have hvn (t : I) : v t≠0 := hne t
  have hve : v 1=v 0 := Prod.ext heA heB
  have hw' : loopWinding (pairLoop v hvc hvn hve) = -2 :=
    (pair_direction_winding _ _ hne hA hB heA heB).trans hw
  have hvec : planarLoopVector (diskPotential d sg) (endρ d R) θ₀=rotatedVector θ₀ v := by
    funext t
    exact disk_boundary_gradient d sg R _ hη hR hb
  have htotal := winding_rotate θ₀ v hvc hvn hve
  rw [hw'] at htotal
  norm_num at htotal
  exact ⟨hR,hb,rotated_transfer θ₀ _ v hvc hvn hve hvec (-1) htotal⟩

theorem ring_absolute_winding (h : d.General) (hη : 0<eta d) (sg : ℝ) (hsg : sg^2=1) :
    ∃ θ₀ R₀ : ℝ, 0<R₀ ∧ ∀ R>R₀, 0<R ∧ |eta d|<R^2 ∧
      ∀ m, 0<m+endX d sg R →
      ∃ (hc : Continuous (planarLoopVector (ringPotential d m) (m+endX d sg R) θ₀))
        (hn : ∀ t, planarLoopVector (ringPotential d m) (m+endX d sg R) θ₀ t≠0)
        (he : planarLoopVector (ringPotential d m) (m+endX d sg R) θ₀ 1=
          planarLoopVector (ringPotential d m) (m+endX d sg R) θ₀ 0),
        loopWinding (pairLoop _ hc hn he) = (if sg=1 then -1 else 3) := by
  obtain ⟨θ₀,R₀,hR₀,H⟩ := positive_scaled_large_R d h sg hsg
  refine ⟨θ₀,R₀,hR₀,?_⟩
  intro R hr
  obtain ⟨hR,hb,HH⟩ := H R hr
  refine ⟨hR,hb,?_⟩
  intro m hm
  let p := (2*Real.sqrt ((R^2-eta d)/2)/R)*R^3
  let q := (1/(m+endX d sg R))*R^4
  have hsqrt : 0<Real.sqrt ((R^2-eta d)/2) := Real.sqrt_pos.mpr (by linarith [le_abs_self (eta d)])
  have hp : 0<p := by dsimp [p]; positivity
  have hq : 0<q := by dsimp [q]; positivity
  obtain ⟨hne,hA,hB,heA,heB,hw⟩ := HH p q hp hq
  let v : I → ℝ × ℝ := fun t => (p*sphereA d sg (1/R) θ₀ t,q*sphereB d sg (1/R) θ₀ t)
  have hvc : Continuous v := (hA.comp continuous_subtypeVal).prodMk (hB.comp continuous_subtypeVal)
  have hvn (t : I) : v t≠0 := hne t
  have hve : v 1=v 0 := Prod.ext heA heB
  have hw' : loopWinding (pairLoop v hvc hvn hve) = -2 :=
    (pair_direction_winding _ _ hne hA hB heA heB).trans hw
  let w : I → ℝ × ℝ := if sg=1 then v else fun t => reflectPair (v t)
  have hsign : sg=1 ∨ sg=-1 := by
    have hh : (sg-1)*(sg+1)=0 := by nlinarith only [hsg]
    rcases mul_eq_zero.mp hh with hh|hh
    · left; linarith
    · right; linarith
  have hwc : Continuous w := by
    unfold w
    split
    · exact hvc
    · exact reflect_cont v hvc
  have hwn (t : I) : w t≠0 := by
    unfold w
    split
    · exact hvn t
    · exact reflect_nonzero _ (hvn t)
  have hwe : w 1=w 0 := by
    unfold w
    split
    · exact hve
    · exact congrArg reflectPair hve
  have hvw : loopWinding (pairLoop w hwc hwn hwe) = (if sg=1 then -2 else 2) := by
    by_cases hs : sg=1
    · have heq : loopWinding (pairLoop w hwc hwn hwe)=loopWinding (pairLoop v hvc hvn hve) := by
        apply same_map_winding
        intro t
        change phase (w t) _ = phase (v t) _
        congr 1
        simp [w,hs]
      simpa [hs] using heq.trans hw'
    · have heq : loopWinding (pairLoop w hwc hwn hwe)=loopWinding (reflectedLoop v hvc hvn hve) := by
        apply same_map_winding
        intro t
        change phase (w t) _ = phase (reflectPair (v t)) _
        congr 1
        simp [w,hs]
      rw [heq,winding_reflect,hw',ite_eq_right hs]
      norm_num
  have hvec : planarLoopVector (ringPotential d m) (m+endX d sg R) θ₀=rotatedVector θ₀ w := by
    funext t
    rw [planarLoopVector,ring_boundary_gradient d sg m R _ hsg hη hR hb hm]
    unfold rotatedVector w
    split
    · rename_i hs
      have hs' : sg*R=R := by rw [hs,one_mul]
      rw [hs']
      rfl
    · rename_i hs
      have hsn := hsign.resolve_left hs
      have hs' : sg*R=-R := by rw [hsn,neg_mul,one_mul]
      rw [hs']
      have he : (2*Real.sqrt ((R^2-eta d)/2)/(-R))*R^3 = -p := by
        simp only [div_neg,neg_mul,p]
      rw [he]
      apply congrArg (rotatePair _)
      apply Prod.ext
      · change (-p)*sphereA d sg (1/R) θ₀ t= -(p*sphereA d sg (1/R) θ₀ t)
        ring
      · rfl
  have htotal := winding_rotate θ₀ w hwc hwn hwe
  rw [hvw] at htotal
  have ht : loopWinding (rotatedLoop θ₀ w hwc hwn hwe) = (if sg=1 then -1 else 3) := by
    rw [htotal]
    split <;> norm_num
  exact rotated_transfer θ₀ _ w hwc hwn hwe hvec _ ht

end
end MultiplicationBudget.ARealIndexLocal
