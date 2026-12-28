module

public import ARealIndexFrame.SphereSeam
public import AEndWinding.CirclePath

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def pairC (v : ℝ × ℝ) : ℂ := ⟨v.1,v.2⟩
theorem pairC_ne (v : ℝ × ℝ) (h : v ≠ 0) : pairC v ≠ 0 := by
  intro he
  exact h (Prod.ext (congrArg Complex.re he) (congrArg Complex.im he))

def normCircle (v : ℝ × ℝ) (hn : v ≠ 0) : Circle :=
  ⟨pairC v/(‖pairC v‖:ℂ),mem_sphere_zero_iff_norm.2 (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr (pairC_ne v hn)))⟩

def phase (v : ℝ × ℝ) (hn : v ≠ 0) : AddCircle (2*Real.pi) :=
  AddCircle.homeomorphCircle'.symm (normCircle v hn)

theorem phase_cont {X : Type*} [TopologicalSpace X] (v : X → ℝ × ℝ)
    (hc : Continuous v) (hn : ∀ t, v t ≠ 0) :
    Continuous (fun t => phase (v t) (hn t)) := by
  apply AddCircle.homeomorphCircle'.symm.continuous.comp
  apply Continuous.subtype_mk
  have H : Continuous (fun t => pairC (v t)) := by
    have he : (fun t => pairC (v t))=fun t => ((v t).1:ℂ)+((v t).2:ℂ)*Complex.I := by
      funext t; apply Complex.ext <;> simp [pairC,Complex.mul_re,Complex.mul_im]
    rw [he]
    fun_prop
  exact H.div (Complex.continuous_ofReal.comp H.norm)
    (fun t => by exact_mod_cast norm_ne_zero_iff.mpr (pairC_ne (v t) (hn t)))

theorem normCircle_of_trig (θ : ℝ)
    (hn : ((Real.cos θ,Real.sin θ) : ℝ × ℝ)≠0) :
    normCircle (Real.cos θ,Real.sin θ) hn=Circle.exp θ := by
  have hunit : ‖pairC (Real.cos θ,Real.sin θ)‖=1 := by
    rw [Complex.norm_def]
    change Real.sqrt (Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ)=1
    rw [show Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ=1 by nlinarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_one]
  apply Circle.ext
  change pairC (Real.cos θ,Real.sin θ)/(‖pairC (Real.cos θ,Real.sin θ)‖:ℂ)=_
  rw [hunit,Complex.ofReal_one,div_one,Circle.coe_exp,Complex.exp_mul_I]
  apply Complex.ext
  · simp [pairC,Complex.mul_re,Complex.cos_ofReal_re,Complex.sin_ofReal_im]
  · simp [pairC,Complex.mul_im,Complex.cos_ofReal_im,Complex.sin_ofReal_re]

theorem phase_of_trig (θ : ℝ) (hn : ((Real.cos θ,Real.sin θ) : ℝ × ℝ)≠0) :
    phase (Real.cos θ,Real.sin θ) hn=(θ : AddCircle (2*Real.pi)) := by
  unfold phase
  rw [normCircle_of_trig,←AddCircle.homeomorphCircle'_apply_mk]
  exact AddCircle.homeomorphCircle'.symm_apply_apply _

theorem normalized_vector_angle (a c r : ℝ) (hr : 0<r) (hsq : r^2=a^2+c^2) :
    ∃ φ : ℝ, Real.cos φ=a/r ∧ Real.sin φ=c/r := by
  have hv : (a/r,c/r) ∈ unitCircle := by
    change (a/r)^2+(c/r)^2=1
    field_simp [hr.ne']
    linarith
  obtain ⟨φ,hφ⟩ := angle_of_unit _ hv
  exact ⟨φ,congrArg Prod.fst hφ,congrArg Prod.snd hφ⟩

def pairLoop (v : I → ℝ × ℝ) (hc : Continuous v)
    (hn : ∀ t, v t ≠ 0) (he : v 1=v 0) :
    Path (phase (v 0) (hn 0)) (phase (v 0) (hn 0)) where
  toFun t := phase (v t) (hn t)
  continuous_toFun := phase_cont v hc hn
  source' := rfl
  target' := by
    congr 1

theorem same_map_winding {p : ℝ} [Fact (0<p)] {x y : AddCircle p}
    (γ : Path x x) (δ : Path y y) (h : ∀ t, γ t=δ t) :
    loopWinding γ=loopWinding δ := by
  obtain ⟨α,hα⟩ := lift_exists γ
  have hα' : ((↑) : ℝ → AddCircle p) ∘ α=δ :=
    funext fun t => (congrFun hα t).trans (h t)
  have h1 : (loopWinding γ : ℝ)=(α 1-α 0)/p := AddCircle.windingNumber_eq_div γ α hα
  have h2 : (loopWinding δ : ℝ)=(α 1-α 0)/p := AddCircle.windingNumber_eq_div δ α hα'
  exact_mod_cast h1.trans h2.symm


end
end MultiplicationBudget.ARealIndexLocal
