module

public import ARealIndex.SphereAxialCompleteSmall
public import ARealIndex.SphereAngular
public import ARealIndex.SphereCircleCompact

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Set Filter Topology
noncomputable section
variable (d : Input ℝ)

def axisPt (ep : ℝ) : ℝ × ℝ := (ep,0)
def axisParam (ep s : ℝ) : ℝ × ℝ := (localCos ep s,s)
def axisPatch (ep a : ℝ) : Set (ℝ × ℝ) :=
  {v | 0<ep*v.1 ∧ |v.2|<a}

theorem axis_patch_open (ep a : ℝ) : IsOpen (axisPatch ep a) := by
  change IsOpen ({v : ℝ × ℝ | 0<ep*v.1} ∩ {v : ℝ × ℝ | |v.2|<a})
  have h1 : Continuous (fun v : ℝ × ℝ => ep*v.1) := by fun_prop
  have h2 : Continuous (fun v : ℝ × ℝ => |v.2|) := by fun_prop
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt h2 continuous_const)

theorem axis_param_cont (ep : ℝ) : Continuous (axisParam ep) := by
  unfold axisParam localCos
  fun_prop

theorem axis_param_zero (ep : ℝ) : axisParam ep 0=axisPt ep := by
  simp [axisParam,axisPt,localCos]

theorem axis_param_mem (ep a s : ℝ) (hep : ep^2=1) (ha : a≤1) (hs : |s|<a) :
    axisParam ep s∈unitCircle ∧ axisParam ep s∈axisPatch ep a := by
  have hs1 := hs.trans_le ha
  refine ⟨localCos_circle ep s hep hs1,⟨?_,hs⟩⟩
  change 0<ep*(ep*Real.sqrt (1-s^2))
  rw [←mul_assoc,←pow_two,hep,one_mul]
  apply Real.sqrt_pos.mpr
  obtain ⟨h1,h2⟩ := abs_lt.mp hs1
  nlinarith [mul_pos (sub_pos.mpr h2) (show 0<1+s by linarith)]

theorem axis_patch_param (ep a : ℝ) (hep : ep^2=1) (_ha : a≤1) (v : ℝ × ℝ)
    (hv : v∈unitCircle) (hV : v∈axisPatch ep a) :
    axisParam ep v.2=v := by
  have h1 : v.1^2+v.2^2=1 := hv
  have h2 : 0<ep*v.1 := hV.1
  apply Prod.ext
  · change ep*Real.sqrt (1-v.2^2)=v.1
    rw [show 1-v.2^2=v.1^2 by linarith]
    rcases sign_two ep hep with rfl|rfl
    · rw [Real.sqrt_sq (by simpa using h2.le),one_mul]
    · rw [Real.sqrt_sq_eq_abs,abs_of_nonpos (by linarith : v.1≤0)]
      ring
  · rfl

theorem axis_nonzero (sg ep : ℝ) (hsg : sg^2=1) (hep : ep^2=1) :
    localU d sg ep 0 0≠0 ∨ localW d sg ep 0 0≠0 := by
  unfold localU localW
  rw [show localCos ep 0=ep by simp [localCos],normU_zero,normW_zero]
  rcases sign_two sg hsg with rfl|rfl <;> rcases sign_two ep hep with rfl|rfl <;>
    split <;> norm_num

theorem axis_local_complete (h : d.General) (sg ep ρ : ℝ) (hsg : sg^2=1) (hep : ep^2=1) (hρ : 0<ρ) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ axisPt ep∈O ∧
      O∩unitCircle⊆Metric.ball (axisPt ep) ρ ∧
      ∃ δ>0, ∀ z, z≠0 → |z|<δ → near d z →
        (∃! v : ℝ × ℝ, v∈unitCircle ∧ v∈O ∧ circleRad d sg v z=0) ∧
        ∀ θ, circlePoint θ∈O → radial (sphereF d sg) θ z=0 →
          0<dx (radial (sphereF d sg)) θ z*dx (sphereF d sg) θ z := by
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), axisParam ep s∈Metric.ball (axisPt ep) ρ := by
    have hp := (axis_param_cont ep).continuousAt (x:=0)
    apply hp.eventually
    rw [axis_param_zero]
    exact Metric.ball_mem_nhds _ hρ
  obtain ⟨r,hr,Hr⟩ := Metric.eventually_nhds_iff.mp hnear
  let r₀ := min 1 r
  have hr₀ : 0<r₀ := lt_min (by norm_num) hr
  have H : ∃ a δ c : ℝ, 0<a ∧ a<r₀ ∧ 0<δ ∧
      ∀ t, t≠0 → |t|<δ →
        (∃! s : ℝ, |s|<a ∧ radial (localF d sg ep) s (t^3)=0) ∧
        ∀ s, |s|<a → radial (localF d sg ep) s (t^3)=0 →
          0<c*dx (radial (localF d sg ep)) s (t^3) ∧ 0<c*dx (localF d sg ep) s (t^3) := by
    rcases axis_nonzero d sg ep hsg hep with hu|hw
    · obtain ⟨a,δ,ha,har,hδ,hh⟩ := sphereU_complete_small d h sg ep hsg hep hu r₀ hr₀
      exact ⟨a,δ,coeffU d sg ep,ha,har,hδ,hh⟩
    · obtain ⟨a,δ,ha,har,hδ,hh⟩ := sphereW_complete_small d h sg ep hsg hep hw r₀ hr₀
      exact ⟨a,δ,coeffW d sg ep,ha,har,hδ,hh⟩
  obtain ⟨a,δ,c,ha,har,hδ,HH⟩ := H
  have ha1 := har.trans_le (min_le_left 1 r)
  let O := axisPatch ep a
  refine ⟨O,axis_patch_open ep a,?_,?_,δ^3,pow_pos hδ _,?_⟩
  · change 0<ep*ep ∧ |(0:ℝ)|<a
    rw [←pow_two,hep,abs_zero]
    exact ⟨by norm_num,ha⟩
  · intro v hv
    have hp := axis_patch_param ep a hep ha1.le v hv.2 hv.1
    rw [←hp]
    exact Hr (y:=v.2) (by
      rw [Real.dist_eq,sub_zero]
      exact hv.1.2.trans (har.trans_le (min_le_right 1 r)))
  · intro z hz hsmall hnearZ
    obtain ⟨t,ht⟩ := cube_surjective z
    have htne : t≠0 := by intro h0; simp [h0] at ht; exact hz ht.symm
    have hts : |t|<δ := by
      apply (show Odd (3:ℕ) by decide).pow_lt_pow.mp
      rwa [←abs_pow,ht]
    obtain ⟨⟨s,⟨hs,hzero⟩,huniq⟩,hcross⟩ := HH t htne hts
    have ⟨hsU,hsO⟩ := axis_param_mem ep a s hep ha1.le hs
    refine ⟨⟨axisParam ep s,⟨hsU,hsO,?_⟩,?_⟩,?_⟩
    · rw [←ht]
      exact hzero
    · intro v hv
      have hp := axis_patch_param ep a hep ha1.le v hv.1 hv.2.1
      have hzr : radial (localF d sg ep) v.2 (t^3)=0 := by
        rw [ht,←circle_local_radial,show (localCos ep v.2,v.2)=v from hp]
        exact hv.2.2
      have he := huniq v.2 ⟨hv.2.1.2,hzr⟩
      rw [←hp,he]
    · intro θ hθ hzr
      have hpos : 0<ep*Real.cos θ := hθ.1
      have hs' : |Real.sin θ|<a := hθ.2
      have hlz : radial (localF d sg ep) (Real.sin θ) (t^3)=0 := by
        rw [ht,←angular_localRadial d sg ep θ z hep hpos]
        exact hzr
      obtain ⟨hA,hB⟩ := hcross (Real.sin θ) hs' hlz
      rw [ht] at hA hB
      obtain ⟨hF,hR⟩ := angular_deriv d sg ep θ z hep hpos hnearZ
      rw [hF,hR]
      have hcc : c≠0 := by intro hh; rw [hh,zero_mul] at hA; linarith
      have hp := mul_pos hA hB
      have hprod : 0<dx (radial (localF d sg ep)) (Real.sin θ) z*dx (localF d sg ep) (Real.sin θ) z := by
        apply (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hcc)).mp
        convert hp using 1; ring
      have hcos : Real.cos θ≠0 := fun hh=>by rw [hh,mul_zero] at hpos; linarith
      convert mul_pos hprod (sq_pos_of_ne_zero hcos) using 1; ring

end
end MultiplicationBudget.ARealIndex.Sphere
