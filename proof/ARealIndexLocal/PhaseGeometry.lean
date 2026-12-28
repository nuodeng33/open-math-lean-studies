module

public import ARealIndexLocal.PlanarBoundary
public import ARealIndexLocal.DirectionPhase

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def phaseDot2 (v w : ℝ × ℝ) := v.1*w.1+v.2*w.2

theorem phaseDot2_self_pos (v : ℝ × ℝ) (hn : v≠0) : 0<phaseDot2 v v := by
  unfold phaseDot2
  by_cases h : v.1=0
  · have h' : v.2≠0 := fun hz => hn (Prod.ext h hz)
    rw [h,zero_mul,zero_add]
    exact mul_self_pos.mpr h'
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

theorem phase_pos_scale (r : ℝ) (hr : 0<r) (v : ℝ × ℝ) (hv : v≠0) :
    phase (r • v) (smul_ne_zero hr.ne' hv)=phase v hv := by
  unfold phase
  congr 1
  apply Circle.ext
  change pairC (r • v)/(‖pairC (r • v)‖:ℂ)=pairC v/(‖pairC v‖:ℂ)
  have he : pairC (r • v)=(r:ℂ)*pairC v := by
    apply Complex.ext <;> simp [pairC,Complex.mul_re,Complex.mul_im]
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,Complex.ofReal_mul]
  have hrc : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  field_simp [hrc]

theorem vector_polar (v : ℝ × ℝ) (hv : v≠0) :
    ∃ r : ℝ, 0<r ∧ ∃ θ : ℝ, v=r • ((Real.cos θ,Real.sin θ) : ℝ × ℝ) := by
  have he := rad2_sq v
  have hr : 0<rad2 v := by
    have hn := phaseDot2_self_pos v hv
    have hs : 0<v.1^2+v.2^2 := by unfold phaseDot2 at hn; nlinarith
    exact Real.sqrt_pos.2 hs
  obtain ⟨θ,hc,hs⟩ := normalized_vector_angle v.1 v.2 (rad2 v) hr he
  refine ⟨rad2 v,hr,θ,?_⟩
  apply Prod.ext
  · rw [Prod.smul_fst,smul_eq_mul,hc]
    field_simp
  · rw [Prod.smul_snd,smul_eq_mul,hs]
    field_simp

theorem trig_ne (θ : ℝ) : ((Real.cos θ,Real.sin θ) : ℝ × ℝ)≠0 := by
  intro h
  have hc := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  change Real.cos θ=0 at hc
  change Real.sin θ=0 at hs
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem phase_rotate (θ : ℝ) (v : ℝ × ℝ) (hv : v≠0) :
    ∀ h : rotatePair θ v≠0,
      phase (rotatePair θ v) h=(θ : AddCircle (2*Real.pi))+phase v hv := by
  obtain ⟨r,hr,φ,hv'⟩ := vector_polar v hv
  subst v
  have hrot : rotatePair θ (r • (Real.cos φ,Real.sin φ)) =
      r • ((Real.cos (θ+φ),Real.sin (θ+φ)) : ℝ × ℝ) := by
    unfold rotatePair
    rw [Real.cos_add,Real.sin_add]
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  intro h
  rw [show phase (rotatePair θ (r • (Real.cos φ,Real.sin φ))) h =
      phase (r • (Real.cos (θ+φ),Real.sin (θ+φ))) (smul_ne_zero hr.ne' (trig_ne _)) by congr 1]
  rw [phase_pos_scale _ hr _ (trig_ne _),phase_of_trig,phase_pos_scale _ hr _ (trig_ne _),phase_of_trig,AddCircle.coe_add]

theorem rotate_nonzero (θ : ℝ) (v : ℝ × ℝ) (hv : v≠0) : rotatePair θ v≠0 := by
  intro h
  have he : phaseDot2 (rotatePair θ v) (rotatePair θ v)=phaseDot2 v v := by
    unfold rotatePair phaseDot2; dsimp only
    linear_combination (v.1^2+v.2^2)*Real.sin_sq_add_cos_sq θ
  rw [h] at he
  have hn := phaseDot2_self_pos v hv
  simp [phaseDot2] at he
  unfold phaseDot2 at hn
  linarith

def reflectPair (v : ℝ × ℝ) : ℝ × ℝ := (-v.1,v.2)

theorem reflect_nonzero (v : ℝ × ℝ) (hv : v≠0) : reflectPair v≠0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact hv (Prod.ext (by simpa [reflectPair] using h1) (by simpa [reflectPair] using h2))

theorem phase_reflect (v : ℝ × ℝ) (hv : v≠0) :
    phase (reflectPair v) (reflect_nonzero v hv)=(Real.pi : AddCircle (2*Real.pi))-phase v hv := by
  obtain ⟨r,hr,φ,hv'⟩ := vector_polar v hv
  subst v
  have he : reflectPair (r • (Real.cos φ,Real.sin φ))=
      r • ((Real.cos (Real.pi-φ),Real.sin (Real.pi-φ)) : ℝ × ℝ) := by
    unfold reflectPair
    rw [Real.cos_sub,Real.sin_sub,Real.cos_pi,Real.sin_pi]
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  rw [show phase (reflectPair (r • (Real.cos φ,Real.sin φ))) _=
      phase (r • (Real.cos (Real.pi-φ),Real.sin (Real.pi-φ))) (smul_ne_zero hr.ne' (trig_ne _)) by congr 1]
  rw [phase_pos_scale _ hr _ (trig_ne _),phase_of_trig,phase_pos_scale _ hr _ (trig_ne _),phase_of_trig,AddCircle.coe_sub]

end
end MultiplicationBudget.ARealIndexLocal
