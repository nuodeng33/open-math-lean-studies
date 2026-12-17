module

public import MAISO2Minimax

@[expose] public section

/-! A single second-moment bound for arbitrary adaptive randomized Plans.
Testing only affine functionals of expected loss avoids discrete-tape
and measurability restrictions. Noise enters as (1+b²)^n. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

def sqFactor (ζ : ℝ) := 1+(1-2*ζ)^2

theorem sqFactor_ge (ζ : ℝ) : 1 ≤ sqFactor ζ := le_add_of_nonneg_right (sq_nonneg _)

def probe (a b t y : ℝ) := 2*t*(a+b*y)-t^2

theorem probe_le (a b t y : ℝ) : probe a b t y ≤ (a+b*y)^2 := by
  unfold probe
  nlinarith [sq_nonneg (a+b*y-t)]

def probeSum (a b : ℝ) (v y : I → ℝ) := ∑ i, probe a b (v i) (y i)

theorem probe_average {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a b : ℝ) (v : I → ℝ) (f : Ω → I → ℝ)
    (hi : ∀ i, Integrable (fun w => f w i) μ) {D : ℝ} (hd : ∀ w, probeSum a b v (f w) ≤ D) :
    probeSum a b v (fun i => ∫ w, f w i ∂μ) ≤ D := by
  let F := fun i w => probe a b (v i) (f w i)
  have hf (i : I) : Integrable (F i) μ :=
    (((integrable_const a).add ((hi i).const_mul b)).const_mul (2*v i)).sub (integrable_const _)
  have hh : (∑ i, ∫ w, F i w ∂μ) ≤ D := by
    rw [← integral_finsetSum _ (fun i _ => hf i)]
    simpa using integral_mono (integrable_finsetSum _ (fun i _ => hf i))
      (integrable_const D) hd
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hh
  intro i _
  unfold F probe
  rw [integral_sub (show Integrable (fun w => 2*v i*(a+b*f w i)) μ from
    ((integrable_const a).add ((hi i).const_mul b)).const_mul (2*v i))
    (integrable_const _),integral_const_mul,integral_add (integrable_const a)
      ((hi i).const_mul b),integral_const_mul]
  simp

theorem probe_step (a b t u v : ℝ) (π : Policy Q) (q : Q) :
    sqFactor ζ * probe a b t ((1-freqAt ζ π q)*u+freqAt ζ π q*v) ≤
      (sqFactor ζ)^2/2 *
       (probe a b (2*t*(1-freqAt ζ π q)/sqFactor ζ) u +
        probe a b (2*t*freqAt ζ π q/sqFactor ζ) v) := by
  have hf := sqFactor_ge ζ
  have hg : sqFactor ζ ≠ 0 := by linarith
  have hw : (2*(1-freqAt ζ π q)^2+2*(freqAt ζ π q)^2) ≤ sqFactor ζ := by
    have h0 := (π q).property.1
    have h1 := (π q).property.2
    unfold freqAt sqFactor
    linarith only [mul_nonneg (sq_nonneg (1-2*ζ)) (mul_nonneg h0 (sub_nonneg.mpr h1))]
  unfold probe
  field_simp
  linarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hw)]

#print axioms probe_step
#print axioms probe_average

omit [Fintype G] in
theorem Plan.information (hg : Plan Q K ζ n g) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (i : G) (X : I → Table (K i)) (π : I → Policy Q)
    (a b D : ℝ) (hD : 0 ≤ D)
    (test : ∀ y : Report K, ∀ v : I → ℝ, (∀ j, 0 ≤ v j) →
       probeSum a b v (fun j => cost i (X j) y) ≤ D)
    (v : I → ℝ) (hv : ∀ j, 0 ≤ v j) :
    probeSum a b v (fun j => g (π j) i (X j)) ≤ (sqFactor ζ)^n * D := by
  have hf := sqFactor_ge ζ
  have hp : 0 < sqFactor ζ := by linarith
  induction hg generalizing v with
  | stop n μ =>
    letI := μ.property
    apply le_trans _ (le_mul_of_one_le_left hD (one_le_pow₀ hf))
    exact probe_average μ.val a b v (fun y j => cost i (X j) y)
      (fun j => cost_int μ i (X j)) (fun y => test y v hv)
  | tape μ g _ hi ih =>
    exact probe_average μ a b v (fun w j => g w (π j) i (X j))
      (fun j => hi (π j) i (X j)) (fun w => ih w v hv)
  | @ask n q u w _ _ ihl ihr =>
    let vl := fun j => 2*v j*(1-freqAt ζ (π j) q)/sqFactor ζ
    let vr := fun j => 2*v j*freqAt ζ (π j) q/sqFactor ζ
    have hl : ∀ j, 0 ≤ vl j := fun j =>
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hv j))
        (sub_nonneg.mpr (freq_unit hz (π j) q).2)) hp.le
    have hr : ∀ j, 0 ≤ vr j := fun j =>
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hv j)) (freq_unit hz (π j) q).1) hp.le
    apply le_of_mul_le_mul_left _ hp
    apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left (add_le_add (ihl vl hl) (ihr vr hr))
      (show 0 ≤ (sqFactor ζ)^2/2 by positivity)) (le_of_eq (by rw [pow_succ]; ring)))
    unfold probeSum
    rw [Finset.mul_sum, ←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => probe_step a b (v j) _ _ (π j) q)

#print axioms Plan.information

open MAIS.O2.Sparse
variable {P H : Type} [Fintype P] [Fintype H] {W : H → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K} {δ : ℝ}

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype H] in
theorem optimal_admissible (A : MatrixData K P W) (hd : 0 ≤ δ) (i : G) (x : Table (K i)) :
    ∃ π, legal A δ π i x := by
  let π : Policy (Ask P W) := fun ⟨b,t,w⟩ =>
    ⟨best (advantage A b t.val i x) w,(best_mem _).1 w,(best_mem _).2 w⟩
  refine ⟨π,?_⟩
  intro b t
  change r (advantage A b t.val i x) (best (advantage A b t.val i x)) ≤ δ
  rw [r_eq,base_best,sub_self]
  exact hd

omit [Fintype H] in
theorem risk_probe (A : MatrixData K P W) (hd : 0 ≤ δ) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (n : ℕ) (i : G) (X : I → Table (K i)) [Nonempty I] (hx : ∀ j, X j ∈ N i)
    (a b D t : ℝ) (hb : b ≤ 0) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (test : ∀ y : Report K, ∀ v : I → ℝ, (∀ j, 0 ≤ v j) →
       probeSum a b v (fun j => cost i (X j) y) ≤ D) :
    (Fintype.card I:ℝ)*probe a b t (R (experiment N A δ) ζ n) ≤ (sqFactor ζ)^n * D := by
  let S := experiment N A δ
  let T := {r : ℝ | (Fintype.card I:ℝ)*probe a b t r ≤ (sqFactor ζ)^n * D}
  have hc : IsClosed T := isClosed_le (by unfold probe; fun_prop) continuous_const
  letI : Nonempty G := ⟨i⟩
  have hs : active N := ⟨i,X (Classical.arbitrary I),hx _⟩
  have hm : R S ζ n ∈ closure (ceilings S ζ n) :=
    csInf_mem_closure (ceil_nonempty S ζ n) (ceil_bdd (possible hs A hd) hz n)
  suffices ceilings S ζ n ⊆ T from closure_minimal this hc hm
  rintro u ⟨g,hg,hgu⟩
  choose π hπ using fun j => optimal_admissible A hd i (X j)
  apply le_trans _ (hg.information hz i X π a b D hD test (fun _ => t) (fun _ => ht))
  unfold probeSum
  rw [←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const]
  refine Finset.sum_le_sum (fun j _ => ?_)
  unfold probe
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left
    (hgu (π j) i (X j) ⟨hx j,hπ j⟩) hb) ht]

#print axioms risk_probe

end
end MAIS.O2.Radius
