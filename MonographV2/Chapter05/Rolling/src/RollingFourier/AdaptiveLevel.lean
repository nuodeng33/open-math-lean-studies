module
public import RollingFourier.AdaptiveGate
public import RollingFourier.LevelRetained

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset OriginalOuter CutRanks Variations Specialization ProjectiveSections LocalFlags
open scoped NNReal
noncomputable section
variable {K : Type} [Field K] [CharZero K]
variable {L R : Type} [Fintype L] [Fintype R] [MeasurableSpace L] [MeasurableSpace R]
  [MeasurableSingletonClass L] [MeasurableSingletonClass R]

theorem adaptive_level_complete {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n) (s : Reach P p)
    (gate : ℕ → ℕ) (hg : StrictMono gate) (N cut quota : ℕ) (hcut : p+cut≤n)
    (hgate : ∀ i<N, gate i<cut) (hquota : 0<quota) (hN : 0<N)
    (x : L → ℕ) (y : R → ℕ) (w : L → ℝ) (v : R → ℝ)
    (hw : ∀ a, 0≤w a) (hm : ∑ a, w a=1) (hv : ∀ b, 0≤v b) (hvm : ∑ b, v b=1)
    (D M : ℕ) (hM : D≤(s.val.filter fun a=>M≤a).card)
    (hcost : ∀ i, p+gate i<n → P.loss ⊤ (p+gate i)<D)
    (hx : ∀ a, x a∈s.val ∧ 0<x a ∧ x a≤M) (hy : ∀ b, y b∈s.val ∧ 0<y b ∧ y b≤M)
    (C Wold s₀ : ℝ) (hC : 0≤C) (hWold : 0<Wold) (hs₀ : 0≤s₀)
    (hsmall₁ : ∀ U, U.card<D → setMass w (fun a => (x a:ℤ)) U≤C*((U.card:ℝ)+s₀)/Wold)
    (hsmall₂ : ∀ U, U.card<D → setMass v (fun b => (y b:ℤ)) U≤C*((U.card:ℝ)+s₀)/Wold)
    (B : ℝ≥0) (hfee : ∀ i, p+gate i<n → (P.loss ⊤ (p+gate i):ℝ)≤B)
    (α ε Δw Δr : ℝ) (hα0 : 0≤α) (hα1 : α≤1/2) (hα : α*(N:ℝ)=2*quota)
    (hε0 : 0<ε) (hε1 : ε≤1/2) (hΔw : 0≤Δw) (hΔr : 0≤Δr)
    (hcrude : C*((B:ℝ)+2*s₀)/Wold≤ε/4)
    (bad : Set (ℕ→L×R)) (η : ℝ)
    (hbad : (Measure.infinitePi (fun _ : ℕ => (lawPMF (prodWeight w v)
      (fun a => mul_nonneg (hw a.1) (hv a.2)) (prodWeight_total w v hm hvm)).toMeasure)).real bad≤η)
    (hprob : Real.exp (-(quota:ℝ)^2/(8*(N:ℝ))) + Real.exp (-(ε*(quota:ℝ)/2)^2/(2*(N:ℝ))) +
      (η+(Real.exp (-Δw^2/(2*(N:ℝ)*(B:ℝ)^2))+Real.exp (-Δr^2/(2*(N:ℝ)))))<1) :
    let x' := fun a : L×R => x a.1
    let y' := fun a : L×R => y a.2
    let allowed := adaptiveAllowed valid s gate x' y'
    let cost := adaptiveCost valid s gate x' y'
    ∃ ω : Experiment (L×R), let h := historyAt quota allowed N ω
      ∃ S : Finset (Fin h.proposals.length), S.card=quota ∧ h.accepted=quota ∧
        h.proposals.length=quota+h.rejected ∧ S.image Fin.val=h.retained ∧
        (h.proposals.length:ℝ)<(1+ε)*quota ∧ h.proposals.length≤2*quota ∧ ω.2∉bad ∧
        ((h.rejected:ℝ))≤C*α/Wold*(2*((∑ i∈historyOrdinary quota allowed ω N,
         cost (historyAt quota allowed i ω))+Δw)+(N:ℝ)*(2*s₀))+Δr ∧
        ∀ j∈S, x' (ω.2 j.val)+y' (ω.2 j.val)∈
          (replayPrefix valid s (globalHistoryAction gate h x' y') cut hcut).val := by
  classical
  dsimp only
  let x' := fun a : L×R => x a.1
  let y' := fun a : L×R => y a.2
  let allowed := adaptiveAllowed valid s gate x' y'
  let cost := adaptiveCost valid s gate x' y'
  let μ := lawPMF (prodWeight w v) (fun a => mul_nonneg (hw a.1) (hv a.2)) (prodWeight_total w v hm hvm)
  have hcb : ∀ h, cost h∈Set.Icc (0:ℝ) (B:ℝ) := adaptive_cost_bounds valid s gate x' y' B B.coe_nonneg hfee
  have hd : ∀ h, μ.toMeasure.real {a | allowed h a=false}≤C*(cost h+2*s₀)/Wold :=
    adaptive_rejection_mass valid s gate x y w v hw hm hv hvm D M hM hcost hx hy C Wold s₀ hC hWold hs₀ hsmall₁ hsmall₂
  have hsmall : ∀ h, μ.toMeasure.real {a | allowed h a=false}≤ε/4 := by
    intro h
    exact (hd h).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (hcb h).2 _) hC) hWold.le).trans hcrude)
  obtain ⟨ω,S,hcard,hfilled,hlen,hS,ht,ht2,hgood,hcharge⟩ := level_complete_retained_prefix
    α hα0 hα1 μ quota N hquota hN hα allowed cost B hcb ε hε0 hε1 hsmall C Wold (2*s₀) Δw Δr
    hC hWold (by positivity) hΔw hΔr hd bad η hbad hprob
  refine ⟨ω,S,hcard,hfilled,hlen,hS,ht,ht2,hgood,hcharge,?_⟩
  intro j hj
  have hmem : j.val∈(historyAt quota allowed N ω).retained := by
    rw [← hS]
    exact mem_image.2 ⟨j,hj,rfl⟩
  exact adaptive_retained_pivots valid s gate hg quota N cut hcut hgate ω.1 ω.2 x' y' j.val hmem
end
end MultiplicationBudget.RollingFourier
