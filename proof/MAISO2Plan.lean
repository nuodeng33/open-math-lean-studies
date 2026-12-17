module

public import O2PalomarNumerals

public import MAISO2Outside

@[expose] public section

/-! Finite-budget adaptive experiments. A plan is specified by the
inductive generation of its expected loss function, simultaneously at
all precommitted policies, input graphs and CPTs. Asking a query leaves
two independent subplans, one per outcome. Arbitrary private coins or
tapes (including an initial random choice of a whole deterministic
contingent plan) integrate such functions. A tape need only have
well-defined expected losses. Stopping early wastes unused samples. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}

abbrev Coin := ↥(Icc (0:ℝ) 1)
abbrev Policy (Q : Type) := Q → Coin
abbrev Payoff (Q : Type) (K : G → Type) := Policy Q → Risk K
abbrev Law (Q : Type) (K : G → Type) := ∀ i, Set (Policy Q × Table (K i))

def freqAt (ζ : ℝ) (π : Policy Q) (q : Q) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  ζ+(1-2*ζ)*(π q : ℝ)

theorem freq_unit {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) (π : Policy Q) (q : Q) :
    freqAt ζ π q ∈ Icc (0:ℝ) 1 := by
  have hb : 0 ≤ 1-2*ζ := by linarith [hz.2]
  unfold freqAt
  exact ⟨add_nonneg hz.1 (mul_nonneg hb (π q).property.1),
    by linarith [mul_le_of_le_one_right hb (π q).property.2,hz.1]⟩

inductive Plan (Q : Type) (K : G → Type) [∀ i, Fintype (K i)] (ζ : ℝ) :
    ℕ → Payoff Q K → Prop where
  | stop (N : ℕ) (μ : Randomized K) : Plan Q K ζ N (fun _ => E μ)
  | ask {N : ℕ} (q : Q) {u v : Payoff Q K} (left : Plan Q K ζ N u)
      (right : Plan Q K ζ N v) :
      Plan Q K ζ (N+1) (fun π i x => (1-freqAt ζ π q)*u π i x + freqAt ζ π q*v π i x)
  | tape {N : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (g : Ω → Payoff Q K)
      (child : ∀ w, Plan Q K ζ N (g w))
      (hi : ∀ π i x, Integrable (fun w => g w π i x) μ) :
      Plan Q K ζ N (fun π i x => ∫ w, g w π i x ∂μ)

def fiber (S : Law Q K) (π : Policy Q) : Family K := fun i => {x | (π,x) ∈ S i}

def ceilings (S : Law Q K) (ζ : ℝ) (N : ℕ) :=
  {t : ℝ | ∃ g : Payoff Q K, Plan Q K ζ N g ∧ ∀ π i x, (π,x) ∈ S i → g π i x ≤ t}

def R (S : Law Q K) (ζ : ℝ) (N : ℕ) := sInf (ceilings S ζ N)
def viable (S : Law Q K) := ∃ π, active (fiber S π)

variable {ζ : ℝ} {N : ℕ} {g : Payoff Q K} {S : Law Q K}

omit [Fintype G] in
theorem Plan.bounds (h : Plan Q K ζ N g) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (π : Policy Q)
    (i : G) (x : Table (K i)) : g π i x ∈ Icc (0:ℝ) 1 := by
  induction h with
  | stop _ μ => exact E_bound μ i x
  | ask q _ _ hl hr =>
    obtain ⟨h0,h1⟩ := freq_unit hz π q
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr h1) hl.1) (mul_nonneg h0 hr.1),
      by linarith [mul_le_mul_of_nonneg_left hl.2 (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left hr.2 h0]⟩
  | tape μ g _ hi ih =>
    refine ⟨integral_nonneg (fun w => (ih w).1),?_⟩
    simpa using integral_mono (hi π i x) (integrable_const (1:ℝ))
      (fun w => (ih w).2)

theorem Plan.safe (h : Plan Q K ζ N g) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (π : Policy Q)
    (C : Family K) : Safe C (g π) := by
  induction h with
  | stop _ μ => exact safe_E C μ
  | ask q _ _ hl hr => exact safe_coin hl hr (freq_unit hz π q)
  | tape μ g _ hi ih => exact safe_average μ C (fun w => g w π) ih (hi π)

theorem Plan.pad (h : Plan Q K ζ N g) {M : ℕ} (hm : N ≤ M) : Plan Q K ζ M g := by
  induction h generalizing M with
  | stop _ μ => exact Plan.stop M μ
  | ask q _ _ hl hr =>
    cases M with
    | zero => omega
    | succ m => exact Plan.ask q (hl (Nat.le_of_succ_le_succ hm)) (hr (Nat.le_of_succ_le_succ hm))
  | tape μ g _ hi ih => exact Plan.tape μ g (fun w => ih w hm) hi

omit [Fintype G] in
theorem ceil_nonempty [Nonempty G] (S : Law Q K) (ζ : ℝ) (N : ℕ) :
    (ceilings S ζ N).Nonempty := by
  let μ : Randomized K :=
    ⟨Measure.dirac ((Classical.arbitrary G,fun i => zeroTable _) : Report K),inferInstance⟩
  exact ⟨1,_,Plan.stop N μ,fun _ i x _ => (E_bound μ i x).2⟩

theorem ceil_bdd (hs : viable S) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (N : ℕ) :
    BddBelow (ceilings S ζ N) := by
  obtain ⟨π,i,x,hx⟩ := hs
  refine ⟨0,?_⟩
  rintro t ⟨g,hg,ht⟩
  exact (hg.bounds hz π i x).1.trans (ht π i x hx)

theorem common_lower [Nonempty G] (hz : ζ ∈ Ico (0:ℝ) (1/2)) (N : ℕ)
    {C : Family K} (hc : ∀ i, IsCompact (C i)) (ha : active C)
    {π : Policy Q} (hp : C ≤ fiber S π) : score C ≤ R S ζ N := by
  refine le_csInf (ceil_nonempty S ζ N) ?_
  rintro t ⟨g,hg,ht⟩
  exact safe_lower hc ha (hg.safe hz π C) (fun i x hx => ht π i x (hp i hx))

#print axioms Plan.bounds
#print axioms Plan.pad
#print axioms common_lower

end
end MAIS.O2.Radius
