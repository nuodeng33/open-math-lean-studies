import FourChartOpen
open Set Filter
open scoped Topology
namespace MF01.FourBoundary
noncomputable section

def chartOpen (q : Five) : Prop :=
  ∀ U ∈ 𝓝 q, chart '' U ∈ 𝓝[closure (range chart)] (chart q)

theorem chart_good_open (q : Five) (h : chartGood q) : chartOpen q := by
  obtain ⟨f,hc,hbase,hev⟩ := chart_local_section q h
  intro U hU
  have hΔc : Continuous (fun p : Four => delta (quadInput p)) := by unfold delta quadInput; fun_prop
  have hc0 : closure (range chart) ⊆ {p | 0 ≤ delta (quadInput p)} :=
    closure_minimal (by rintro _ ⟨x,rfl⟩; exact chart_delta_nonnegative x)
      (isClosed_le continuous_const hΔc)
  rw [mem_nhdsWithin_iff_eventually]
  have hu : U ∈ 𝓝 (f (chart q)) := by rw [hbase]; exact hU
  have heU : ∀ᶠ p in 𝓝 (chart q), f p ∈ U := hc hu
  filter_upwards [heU,hev] with p hp hsec hmem
  exact ⟨f p,hp,hsec (hc0 hmem)⟩

theorem curve_obstructs (q : Five) (g : ℝ → Four) (hc : ContinuousAt g 0)
    (hbase : g 0=chart q) (U : Set Five) (hU : U∈𝓝 q)
    (hev : ∀ᶠ u : ℝ in 𝓝[>] 0, g u ∈ range chart ∧ g u ∉ chart '' U) :
    ¬ chartOpen q := by
  intro ho
  have h : Tendsto g (𝓝[>] 0) (𝓝[closure (range chart)] (chart q)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact hbase ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with u hu
      exact subset_closure hu.1
  have ev := h (ho U hU)
  have hx : ∀ᶠ u : ℝ in 𝓝[>] 0, False := by
    filter_upwards [ev,hev] with u hu hu'
    exact hu'.2 hu
  exact (Filter.Eventually.exists hx).elim (fun _ h => h)

theorem chart_range_of_root (a v w z y : ℝ) (hy : 0<y)
    (hq : a*y^2-z*y-v*w/2=0) : (a,v,w,z)∈range chart := by
  obtain ⟨s,t,e,F,G,_,hA,hV,hW,hZ⟩ := chart_lift_positive_root a v w z y hy hq
  exact ⟨(s,t,e,F,G),by simp only [chart,← hA,← hV,← hW,← hZ]⟩

theorem chart_quadratic_eq (q : Five) :
    Qeq (quadInput (chart q)) (q.2.2.1^2) := by
  rcases q with ⟨s,t,e,F,G⟩
  exact chart_quadratic s t e F G

theorem chart_ne_open_e_nonzero_w_zero (q : Five) (he : q.2.2.1≠0)
    (ha : (chart q).1=0) (hw : (chart q).2.2.1=0) : ¬ chartOpen q := by
  rcases q with ⟨s,t,e,F,G⟩
  let q0 : Five := (s,t,e,F,G)
  have hz : (chart q0).2.2.2=0 := by
    have heG : G=0 := by
      change -2*e*G=0 at hw
      exact (mul_eq_zero.mp hw).resolve_left (mul_ne_zero (by norm_num) he)
    change -2*s*t*e^2-2*F*G=0
    change -2*s*t=0 at ha
    rw [ha,heG]; ring
  let v := (chart q0).2.1
  let y := e^2+1
  let g (u : ℝ) : Four := (u,v+u,0,u*y)
  have hbase : g 0=chart q0 := by
    unfold g v
    apply Prod.ext
    · simpa using ha.symm
    apply Prod.ext
    · simp
    apply Prod.ext
    · simpa using hw.symm
    · simpa using hz.symm
  let U : Set Five := {p | p.2.2.1^2≠y}
  have hU : U ∈ 𝓝 q0 := by
    have hopen : IsOpen U := isOpen_ne.preimage (by fun_prop : Continuous fun p : Five => p.2.2.1^2)
    apply hopen.mem_nhds
    dsimp [U,y,q0]; linarith
  apply curve_obstructs q0 g (by unfold g; fun_prop) hbase U hU
  have evp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0<u := self_mem_nhdsWithin
  have evv : ∀ᶠ u : ℝ in 𝓝[>] 0, v+u≠0 := by
    by_cases hv : v=0
    · filter_upwards [evp] with u hu; simpa [hv] using hu.ne'
    · exact mem_nhdsWithin_of_mem_nhds ((isOpen_ne.preimage (by fun_prop : Continuous fun u : ℝ => v+u)).mem_nhds (by simpa using hv))
  filter_upwards [evp,evv] with u hu hv
  constructor
  · apply chart_range_of_root _ _ _ _ y (by unfold y; positivity)
    unfold y
    ring
  · rintro ⟨p,hpu,hpg⟩
    have hne : p.2.2.1≠0 := by
      intro hpe
      have hh := congrArg (fun w : Four => w.2.1) hpg
      change -2*p.2.2.1*p.2.2.2.1=v+u at hh
      rw [hpe] at hh; ring_nf at hh
      exact hv (by linarith)
    have hh := chart_quadratic_eq p
    rw [hpg] at hh
    change u*(p.2.2.1^2)^2-(u*y)*p.2.2.1^2-(v+u)*0/2=0 at hh
    have hprod : u*p.2.2.1^2*(p.2.2.1^2-y)=0 := by nlinarith [hh]
    have heq := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hu.ne' (pow_ne_zero _ hne))
    exact hpu (sub_eq_zero.mp heq)

theorem chart_ne_open_e_nonzero_v_zero (q : Five) (he : q.2.2.1≠0)
    (ha : (chart q).1=0) (hw : (chart q).2.1=0) : ¬ chartOpen q := by
  rcases q with ⟨s,t,e,F,G⟩
  let q0 : Five := (s,t,e,F,G)
  have hz : (chart q0).2.2.2=0 := by
    have heG : F=0 := by
      change -2*e*F=0 at hw
      exact (mul_eq_zero.mp hw).resolve_left (mul_ne_zero (by norm_num) he)
    change -2*s*t*e^2-2*F*G=0
    change -2*s*t=0 at ha
    rw [ha,heG]; ring
  let v := (chart q0).2.2.1
  let y := e^2+1
  let g (u : ℝ) : Four := (u,0,v+u,u*y)
  have hbase : g 0=chart q0 := by
    unfold g v
    apply Prod.ext
    · simpa using ha.symm
    apply Prod.ext
    · simpa using hw.symm
    apply Prod.ext
    · simp
    · simpa using hz.symm
  let U : Set Five := {p | p.2.2.1^2≠y}
  have hU : U ∈ 𝓝 q0 := by
    have hopen : IsOpen U := isOpen_ne.preimage (by fun_prop : Continuous fun p : Five => p.2.2.1^2)
    apply hopen.mem_nhds
    dsimp [U,y,q0]; linarith
  apply curve_obstructs q0 g (by unfold g; fun_prop) hbase U hU
  have evp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0<u := self_mem_nhdsWithin
  have evv : ∀ᶠ u : ℝ in 𝓝[>] 0, v+u≠0 := by
    by_cases hv : v=0
    · filter_upwards [evp] with u hu; simpa [hv] using hu.ne'
    · exact mem_nhdsWithin_of_mem_nhds ((isOpen_ne.preimage (by fun_prop : Continuous fun u : ℝ => v+u)).mem_nhds (by simpa using hv))
  filter_upwards [evp,evv] with u hu hv
  constructor
  · apply chart_range_of_root _ _ _ _ y (by unfold y; positivity)
    unfold y
    ring
  · rintro ⟨p,hpu,hpg⟩
    have hne : p.2.2.1≠0 := by
      intro hpe
      have hh := congrArg (fun w : Four => w.2.2.1) hpg
      change -2*p.2.2.1*p.2.2.2.2=v+u at hh
      rw [hpe] at hh; ring_nf at hh
      exact hv (by linarith)
    have hh := chart_quadratic_eq p
    rw [hpg] at hh
    change u*(p.2.2.1^2)^2-(u*y)*p.2.2.1^2-0*(v+u)/2=0 at hh
    have hprod : u*p.2.2.1^2*(p.2.2.1^2-y)=0 := by nlinarith [hh]
    have heq := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hu.ne' (pow_ne_zero _ hne))
    exact hpu (sub_eq_zero.mp heq)

theorem chart_ne_open_e_zero_z_zero (q : Five) (he : q.2.2.1=0)
    (hz : (chart q).2.2.2=0) : ¬ chartOpen q := by
  rcases q with ⟨s,t,e,F,G⟩
  change e=0 at he
  subst e
  let q0 : Five := (s,t,0,F,G)
  let a := (chart q0).1
  let g (u : ℝ) : Four := (a+u,u,0,(a+u)*u^4)
  have hbase : g 0=chart q0 := by
    unfold g a
    apply Prod.ext
    · simp
    apply Prod.ext
    · simp [chart,q0]
    apply Prod.ext
    · simp [chart,q0]
    · simpa using hz.symm
  let M := |F|+1
  have hM : 0<M := by unfold M; positivity
  let U : Set Five := {p | |p.2.2.2.1|<M}
  have hU : U∈𝓝 q0 := by
    have hopen : IsOpen U := isOpen_Iio.preimage (by fun_prop : Continuous fun p : Five => |p.2.2.2.1|)
    apply hopen.mem_nhds
    dsimp [U,M,q0]
    linarith
  apply curve_obstructs q0 g (by unfold g; fun_prop) hbase U hU
  have evp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0<u := self_mem_nhdsWithin
  have evsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1/(2*M) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  have eva : ∀ᶠ u : ℝ in 𝓝[>] 0, a+u≠0 := by
    by_cases ha : a=0
    · filter_upwards [evp] with u hu; simpa [ha] using hu.ne'
    · exact mem_nhdsWithin_of_mem_nhds ((isOpen_ne.preimage (by fun_prop : Continuous fun u : ℝ => a+u)).mem_nhds (by simpa using ha))
  filter_upwards [evp,evsmall,eva] with u hu hs ha
  constructor
  · apply chart_range_of_root _ _ _ _ (u^4) (by positivity)
    ring
  · rintro ⟨p,hpu,hpg⟩
    have hv := congrArg (fun w : Four => w.2.1) hpg
    change -2*p.2.2.1*p.2.2.2.1=u at hv
    have hne : p.2.2.1≠0 := by intro h; rw [h] at hv; ring_nf at hv; linarith
    have hh := chart_quadratic_eq p
    rw [hpg] at hh
    change (a+u)*(p.2.2.1^2)^2-((a+u)*u^4)*p.2.2.1^2-u*0/2=0 at hh
    have hprod : (a+u)*p.2.2.1^2*(p.2.2.1^2-u^4)=0 := by nlinarith [hh]
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero ha (pow_ne_zero _ hne)))
    have habs : |p.2.2.1|=u^2 := by
      have heq' : |p.2.2.1|^2=(u^2)^2 := by rw [sq_abs,heq];ring
      nlinarith [abs_nonneg p.2.2.1,sq_nonneg u]
    have hab := congrArg abs hv
    rw [abs_mul,abs_mul,show |(-2:ℝ)|=2 by norm_num,abs_of_pos hu,habs] at hab
    change |p.2.2.2.1| < M at hpu
    have hlt : 2*u^2*|p.2.2.2.1| < 2*u^2*M := mul_lt_mul_of_pos_left hpu (by positivity)
    have hs' : u*(2*M)<1 := (lt_div_iff₀ (by positivity : 0<2*M)).mp hs
    have hh' := mul_lt_mul_of_pos_left hs' hu
    nlinarith

theorem chart_ne_open_e_zero_z_nonzero (q : Five) (he : q.2.2.1=0)
    (hz : (chart q).2.2.2≠0) : ¬ chartOpen q := by
  rcases q with ⟨s,t,e,F,G⟩
  change e=0 at he
  subst e
  have hFG : F*G≠0 := by
    intro h
    apply hz
    simp only [chart]
    ring_nf
    nlinarith [h]
  let q0 : Five := (s,t,0,F,G)
  let g (u : ℝ) := chart (s,t,u,2*F,G/2)
  have hbase : g 0=chart q0 := by
    simp [g,q0,chart]
    ring
  let U : Set Five := {p | p.2.2.2.1*G-4*F*p.2.2.2.2≠0}
  have hU : U ∈ 𝓝 q0 := by
    have hopen : IsOpen U := isOpen_ne.preimage (by fun_prop : Continuous fun p : Five => p.2.2.2.1*G-4*F*p.2.2.2.2)
    apply hopen.mem_nhds
    change F*G-4*F*G≠0
    intro hz'
    apply hFG
    linarith
  apply curve_obstructs q0 g (by unfold g chart; fun_prop) hbase U hU
  have evp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0<u := self_mem_nhdsWithin
  filter_upwards [evp] with u hu
  refine ⟨⟨(s,t,u,2*F,G/2),rfl⟩,?_⟩
  rintro ⟨p,hpu,hpg⟩
  have hv := congrArg (fun w : Four => w.2.1) hpg
  have hw := congrArg (fun w : Four => w.2.2.1) hpg
  change -2*p.2.2.1*p.2.2.2.1=-2*u*(2*F) at hv
  change -2*p.2.2.1*p.2.2.2.2=-2*u*(G/2) at hw
  have he' : p.2.2.1≠0 := by
    intro he
    rw [he] at hv
    have hF := left_ne_zero_of_mul hFG
    have hprod : u*F≠0 := mul_ne_zero hu.ne' hF
    apply hprod
    nlinarith
  have hrel : (-2*p.2.2.1)*(p.2.2.2.1*G-4*F*p.2.2.2.2)=0 := by
    linear_combination G*hv-4*F*hw
  exact hpu ((mul_eq_zero.mp hrel).resolve_left (mul_ne_zero (by norm_num) he'))

theorem chart_open_iff (q : Five) : chartOpen q ↔ chartGood q := by
  refine ⟨fun ho => ?_,chart_good_open q⟩
  by_cases he : q.2.2.1≠0
  · refine ⟨he,?_⟩
    by_contra h
    push Not at h
    have ha : (chart q).1=0 := by
      change -2*q.1*q.2.1=0
      linear_combination -2*h.1
    rcases mul_eq_zero.mp h.2 with hF|hG
    · apply chart_ne_open_e_nonzero_v_zero q he ha _ ho
      change -2*q.2.2.1*q.2.2.2.1=0; rw [hF,mul_zero]
    · apply chart_ne_open_e_nonzero_w_zero q he ha _ ho
      change -2*q.2.2.1*q.2.2.2.2=0; rw [hG,mul_zero]
  · have he0 := not_ne_iff.mp he
    by_cases hz : (chart q).2.2.2=0
    · exact False.elim (chart_ne_open_e_zero_z_zero q he0 hz ho)
    · exact False.elim (chart_ne_open_e_zero_z_nonzero q he0 hz ho)

#print axioms chart_good_open
#print axioms chart_ne_open_e_nonzero_w_zero
#print axioms chart_ne_open_e_nonzero_v_zero
#print axioms chart_ne_open_e_zero_z_zero
#print axioms chart_ne_open_e_zero_z_nonzero
#print axioms chart_open_iff
end
end MF01.FourBoundary
