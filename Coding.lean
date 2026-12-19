module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Dir (E : Type*) [NormedAddCommGroup E] := ↥(Metric.sphere (0:E) 1)
abbrev Dict (E : Type*) [NormedAddCommGroup E] (m : ℕ) := Fin m → Dir E
abbrev Code (m : ℕ) := Fin m → ℝ

variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

@[simp] theorem unit_norm (u : Dir E) : ‖(u : E)‖ = 1 := by
  simpa [Metric.mem_sphere] using u.property

def fit (U : Dict E m) (z : Code m) : E := ∑ i, z i • (U i : E)

def mass (z : Code m) : ℝ := ∑ i, z i

def cost (lam : ℝ) (y : E) (U : Dict E m) (z : Code m) : ℝ :=
  ‖y - fit U z‖ ^ 2 / 2 + lam * mass z

def loss (lam : ℝ) (y : E) (U : Dict E m) : ℝ :=
  sInf (cost lam y U '' Ici 0)

def Minimizes (lam : ℝ) (y : E) (U : Dict E m) (z : Code m) : Prop :=
  0 ≤ z ∧ cost lam y U z = loss lam y U

@[simp] theorem cost_zero : cost lam y U 0 = ‖y‖ ^ 2 / 2 := by simp [cost, fit, mass]

theorem continuous_cost {X : Type*} [TopologicalSpace X] {f : X → E} {g : X → Dict E m}
    {h : X → Code m} (lam : ℝ) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => cost lam (f x) (g x) (h x) := by
  unfold cost fit mass
  fun_prop

theorem mass_nonneg (hz : 0 ≤ z) : 0 ≤ mass z :=
  Finset.sum_nonneg fun i _ => hz i

theorem le_mass (hz : 0 ≤ z) (i : Fin m) : z i ≤ mass z :=
  Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i)

theorem cost_nonneg (hl : 0 < lam) (hz : 0 ≤ z) : 0 ≤ cost lam y U z :=
  add_nonneg (by positivity) (mul_nonneg hl.le (mass_nonneg hz))

theorem loss_le (hl : 0 < lam) (hz : 0 ≤ z) : loss lam y U ≤ cost lam y U z :=
  csInf_le ⟨0, by
    rintro _ ⟨w, hw, rfl⟩
    exact cost_nonneg hl hw⟩ ⟨z, hz, rfl⟩

theorem loss_le_zero (hl : 0 < lam) : loss lam y U ≤ ‖y‖ ^ 2 / 2 :=
  (loss_le (y := y) (U := U) hl (le_refl (0 : Code m))).trans_eq cost_zero

theorem coord_bound (hl : 0 < lam) (hz : 0 ≤ z) (hc : cost lam y U z ≤ ‖y‖ ^ 2 / 2)
    (i : Fin m) : z i ≤ ‖y‖ ^ 2 / (2 * lam) := by
  rw [le_div_iff₀ (by positivity)]
  unfold cost at hc
  nlinarith [mul_le_mul_of_nonneg_left (le_mass hz i) hl.le, sq_nonneg ‖y - fit U z‖]

theorem min_exists (hl : 0 < lam) (y : E) (U : Dict E m) :
    ∃ z, Minimizes lam y U z := by
  let b : Code m := fun _ => ‖y‖ ^ 2 / (2 * lam)
  have hb : (0 : Code m) ≤ b := fun i => by change 0 ≤ ‖y‖ ^ 2 / (2 * lam); positivity
  obtain ⟨z, hz, hm⟩ := (isCompact_Icc (a := 0) (b := b)).exists_isMinOn
    ⟨0, left_mem_Icc.mpr hb⟩
    (continuous_cost (f := fun _ => y) (g := fun _ => U) (h := id)
      lam continuous_const continuous_const continuous_id).continuousOn
  refine ⟨z, hz.1, (IsLeast.csInf_eq ?_).symm⟩
  refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  by_cases h : cost lam y U w ≤ ‖y‖ ^ 2 / 2
  · exact isMinOn_iff.mp hm _ ⟨hw, coord_bound hl hw h⟩
  exact (isMinOn_iff.mp hm _ (left_mem_Icc.mpr hb)).trans (cost_zero.trans_le (le_of_not_ge h))

theorem loss_nonneg (hl : 0 < lam) : 0 ≤ loss lam y U := by
  obtain ⟨z, hz, he⟩ := min_exists hl y U
  exact he ▸ cost_nonneg (y := y) (U := U) hl hz

theorem continuous_loss (hl : 0 < lam) :
    Continuous fun p : E × Dict E m => loss lam p.1 p.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    let b : Code m := fun _ => (‖p.1‖ + 1) ^ 2 / (2 * lam)
    have h : ∀ᶠ q : E × Dict E m in 𝓝 p, ∀ z ∈ Icc (0 : Code m) b,
        a < cost lam q.1 q.2 z := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro z hz
      exact (continuous_cost lam continuous_fst.fst continuous_fst.snd
        continuous_snd).continuousAt.eventually (lt_mem_nhds (ha.trans_le (loss_le hl hz.1)))
    have h' : ∀ᶠ q : E × Dict E m in 𝓝 p, ‖q.1‖ < ‖p.1‖ + 1 :=
      continuous_fst.norm.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [h, h'] with q hq hq'
    obtain ⟨z, hz, he⟩ := min_exists hl q.1 q.2
    apply lt_of_lt_of_eq _ he
    apply hq z
    refine ⟨hz, fun i => (coord_bound hl hz (he.trans_le (loss_le_zero hl)) i).trans ?_⟩
    exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg q.1]) (by positivity)
  · intro a ha
    obtain ⟨z, hz, he⟩ := min_exists hl p.1 p.2
    have t : ∀ᶠ q : E × Dict E m in 𝓝 p, cost lam q.1 q.2 z < a :=
      (continuous_cost lam continuous_fst continuous_snd continuous_const).continuousAt.eventually
        (gt_mem_nhds (he.trans_lt ha))
    exact t.mono fun _ h => (loss_le hl hz).trans_lt h

end Dictionary
