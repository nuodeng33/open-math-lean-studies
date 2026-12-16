import ParityGuard

/-! The phase switch under one real update is exact; no assumption on
    eventual sign stabilization is needed here. The endpoint map below
    is total and Borel, and only interpreted on convergent trajectories. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Plane Filter MeasureTheory Real
open scoped Topology

variable {η s : ℝ} {S : State} {U : Hidden}

theorem shift_hit (η : ℝ) (S : State) (k n : ℕ) :
    Z η k S ∈ hit η n ↔ S ∈ hit η (k+n) := by
  simp only [hit,Set.mem_setOf_eq,reset]

theorem shift_odd (h : S ∈ minus η) (k : ℕ) : Z η (2*k+1) S ∈ plus η := by
  constructor
  · obtain ⟨n,hn⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, S ∈ hit η (2*n+1) from h.1)
    apply eventually_atTop.mpr
    refine ⟨n,fun j hj => ?_⟩
    rw [shift_hit,show 2*k+1+(2*j+0) = 2*(k+j)+1 by omega]
    exact hn _ (by omega)
  · intro h0
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      (show ∀ᶠ n in atTop, Z η (2*k+1) S ∈ hit η (2*n+1) from h0)
    apply h.2
    apply eventually_atTop.mpr
    refine ⟨k+n+1,fun j hj => ?_⟩
    have hx := (shift_hit ..).mp (hn (j-k-1) (by omega))
    rwa [show 2*k+1+(2*(j-k-1)+1)=2*j+0 by omega] at hx

theorem shift_minus (h : S ∈ minus η) : Z η 1 S ∈ plus η := shift_odd h 0

theorem shift_toEnd (h : ToEnd η (fun n => Z η n S) U) :
    ToEnd η (fun n => Z η n (Z η 1 S)) U := by
  have ht : Tendsto (fun n : ℕ => 1+n) atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 1+n by omega) tendsto_id
  refine ⟨fun _ => rfl,fun n => ?_,fun k => ?_,?_,?_⟩
  · simp only [reset];exact h.2.1 _
  · obtain ⟨n,hn,hf⟩ := h.2.2.1 (k+1)
    refine ⟨n-1,by omega,?_⟩
    simpa only [reset,show 1+(n-1+1)=n+1 by omega,show 1+(n-1)=n by omega] using hf
  · simpa only [reset,Function.comp_def] using h.2.2.2.1.comp ht
  · simpa only [reset,Function.comp_def] using h.2.2.2.2.comp ht

def endpoint (η : ℝ) (S : State) :=
  limsup (fun n => 827 * (u (Z η n S)).2.1 * √η) atTop

@[fun_prop] theorem zm (η : ℝ) (n : ℕ) : Measurable (Z η n) := evolve_m _ _ _ _ _
@[fun_prop] theorem am : Measurable a := (measurable_pi_apply 0).fst
@[fun_prop] theorem um : Measurable u := (measurable_pi_apply 0).snd

@[fun_prop] theorem endpoint_m (η : ℝ) : Measurable (endpoint η) := by
  unfold endpoint
  apply Measurable.limsup (f:=fun n S => 827*(u (Z η n S)).2.1*√η)
  intro n;fun_prop

theorem endpoint_spec (he : 0 < η)
    (h : ToEnd η (fun n => Z η n S) (terminal η s)) : endpoint η S = s := by
  have h1 : 827*(terminal η s).2.1*√η=s := by
    have hr := sqrt_pos_of_pos he
    norm_num [terminal,ray,V]
    field_simp
  have h2 : Continuous (fun U : Hidden => 827*U.2.1*√η) := by fun_prop
  exact ((h2.tendsto _).comp h.2.2.2.2).limsup_eq.trans h1

theorem reset_endpoint (he : 0 < η)
    (h : ToEnd η (fun n => Z η n S) (terminal η s)) :
    endpoint η (Z η 1 S) = endpoint η S :=
  (endpoint_spec he (shift_toEnd h)).trans (endpoint_spec he h).symm

end MAIS.CoinLine.Parity.Original
