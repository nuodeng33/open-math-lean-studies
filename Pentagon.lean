module
public import Wedge
public import TriangleGram
@[expose] public section

/-! Sign changes around the actual L=4 pentagon. Upper bounds on
crossing probabilities suffice; no polar-area theorem is needed. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {v : ℝ≥0}
def P₀ : Point := (0,1)
def P₁ : Point := (4,1)
def P₂ : Point := (4,3)
def P₃ : Point := (3,4)
def P₄ : Point := (0,4)

theorem pentagon_off {u : Hidden} (h0 : gate u P₀ ≤ 0) (h1 : gate u P₁ ≤ 0)
    (h2 : gate u P₂ ≤ 0) (h3 : gate u P₃ ≤ 0) (h4 : gate u P₄ ≤ 0) : u ∈ inactive 4 := by
  intro i
  apply Triangle.triangular (s := Triangle.side i) rfl
  intro k
  cases Triangle.side i
  · fin_cases k
    · change gate u (2,1) ≤ 0
      unfold P₀ at h0
      unfold P₁ at h1
      dsimp [gate] at *
      linarith
    · exact h1
    · exact h2
  · fin_cases k
    · exact h0
    · exact h4
    · exact h3

def opp : Set Hidden := {u | -u ∈ inactive 4}

theorem opp_m : MeasurableSet opp :=
  (inactive_m 4).preimage measurable_neg

theorem opp_probability (hv : v ≠ 0) :
    (hiddenLaw v).real opp = (hiddenLaw v).real (inactive 4) := by
  apply rotation_law hv (T := -LinearMap.id) _ (inactive_m 4)
  intro u
  simp [norm2_sq]

theorem no_gate_zero (hv : v ≠ 0) (x : Point) :
    ∀ᵐ u ∂hiddenLaw v, gate u x ≠ 0 := by
  haveI : NullSingletonClass (γ v) := nullSingletonClass_gaussianReal hv
  have hm : MeasurableSet {u : Hidden | gate u x ≠ 0} :=
    (measurableSet_singleton 0).compl.preimage (by unfold gate;fun_prop)
  rw [hiddenLaw,Measure.ae_prod_iff_ae_ae hm]
  apply (Measure.ae_ae_comm (p := fun a b => gate (a,b) x ≠ 0) hm).mpr
  apply ae_of_all
  intro y
  have h : ∀ᵐ a ∂γ v, a ≠ -(y.1*x.1+y.2*x.2) := by rw [ae_iff];simp
  filter_upwards [h] with a ha
  dsimp [gate]
  intro he
  exact ha (by linarith)

def bit (a : Bool) := if a then 1 else (0:ℕ)
def flag (a : ℝ) := decide (0 < a)

theorem cycle : ∀ a b c d e : Bool,
    2 ≤ bit (a != b)+bit (b != c)+bit (c != d)+bit (d != e)+bit (e != a)
      +2*bit (!(a || b || c || d || e))+2*bit (a && b && c && d && e) := by
  decide +kernel

theorem edge {u : Hidden} {x y : Point} (hx : gate u x ≠ 0) (hy : gate u y ≠ 0) :
    (bit (flag (gate u x) != flag (gate u y)) : ℝ) =
      (crossing x y).indicator (fun _ => (1:ℝ)) u := by
  rcases hx.lt_or_gt with ha|ha <;> rcases hy.lt_or_gt with hb|hb <;>
    simp [bit,flag,crossing,Set.indicator,mul_neg_iff,ha,hb,ha.not_gt,hb.not_gt]

theorem pentagon_bound (u : Hidden) (h0 : gate u P₀ ≠ 0) (h1 : gate u P₁ ≠ 0)
    (h2 : gate u P₂ ≠ 0) (h3 : gate u P₃ ≠ 0) (h4 : gate u P₄ ≠ 0) :
    2 ≤ (crossing P₀ P₁).indicator (fun _ => (1:ℝ)) u +
      (crossing P₁ P₂).indicator (fun _ => (1:ℝ)) u +
      (crossing P₂ P₃).indicator (fun _ => (1:ℝ)) u +
      (crossing P₃ P₄).indicator (fun _ => (1:ℝ)) u +
      (crossing P₄ P₀).indicator (fun _ => (1:ℝ)) u +
      2*(inactive 4).indicator (fun _ => (1:ℝ)) u +
      2*opp.indicator (fun _ => (1:ℝ)) u := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (cycle (flag (gate u P₀)) (flag (gate u P₁))
    (flag (gate u P₂)) (flag (gate u P₃)) (flag (gate u P₄)))
  push_cast at h
  rw [edge h0 h1,edge h1 h2,edge h2 h3,edge h3 h4,edge h4 h0] at h
  refine h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · unfold bit
    split
    next ha =>
      simp [flag] at ha
      rw [indicator_of_mem (pentagon_off ha.1.1.1.1 ha.1.1.1.2 ha.1.1.2 ha.1.2 ha.2)]
      simp
    next => simp [Set.indicator];split <;> norm_num
  · unfold bit
    split
    next ha =>
      simp [flag] at ha
      have hg (x : Point) (hp : 0 < gate u x) : gate (-u) x ≤ 0 := by
        simp [gate] at hp ⊢
        linarith
      have he : u ∈ opp := pentagon_off (hg _ ha.1.1.1.1) (hg _ ha.1.1.1.2)
        (hg _ ha.1.1.2) (hg _ ha.1.2) (hg _ ha.2)
      rw [indicator_of_mem he]
      simp
    next => simp [Set.indicator];split <;> norm_num

#print axioms pentagon_bound
end MAIS.CoinLine.Mixed.Geometry
