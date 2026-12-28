module

public import ARealIndexLocal.PlanarSmooth

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric Set Filter Topology
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section

variable (d : Input ℝ)

def standardPotential (p : ℝ × ℝ × ℝ) :=
  d.potential (invU p.1 p.2.1) (invW d p.1 p.2.1) (invL d p.2.2)

set_option maxRecDepth 4096 in
theorem standardPotential_smooth (p : ℝ × ℝ × ℝ) : ContDiffAt ℝ 2 (standardPotential d) p := by
  unfold standardPotential invU invW invL
  split <;>
    unfold Input.potential Input.quart Input.cubic Input.quadratic Input.linear <;>
    fun_prop

def diskPotential (σ : ℝ) (p : ℝ × ℝ) :=
  standardPotential d (diskBack (eta d) σ p)

def ringPotential (m : ℝ) (p : ℝ × ℝ) :=
  standardPotential d (ringBack (eta d) m p)

theorem diskPotential_smooth (σ : ℝ) (hη : eta d<0) (p : ℝ × ℝ) :
    ContDiffAt ℝ 2 (diskPotential d σ) p :=
  (standardPotential_smooth d _).comp p (diskBack_smooth _ _ hη p)

theorem ringPotential_smooth (m : ℝ) (hη : 0<eta d) (p : ℝ × ℝ) (hp : 0<rad2 p) :
    ContDiffAt ℝ 2 (ringPotential d m) p :=
  (standardPotential_smooth d _).comp p (ringBack_smooth _ _ hη p hp)

def polar (r θ : ℝ) : ℝ × ℝ := (r*Real.cos θ,r*Real.sin θ)

theorem polar_rad (r θ : ℝ) (hr : 0≤r) : rad2 (polar r θ)=r := by
  unfold rad2 polar
  dsimp only
  have H : (r*Real.cos θ)^2+(r*Real.sin θ)^2=r^2 := by
    linear_combination r^2*Real.sin_sq_add_cos_sq θ
  rw [H,Real.sqrt_sq hr]

theorem diskEnd_eq (σ R θ : ℝ) (_hR : 0<R) (hb : |eta d|<R^2) :
    diskBack (eta d) σ (polar (endρ d R) θ)=(endX d σ R,endY d R θ,endZ d R θ) := by
  have hρ : 0≤(R^2+eta d)/2 := by linarith [neg_abs_le (eta d)]
  have H : (endρ d R*Real.cos θ)^2+(endρ d R*Real.sin θ)^2-eta d=(R^2-eta d)/2 := by
    have he : (endρ d R)^2=(R^2+eta d)/2 := Real.sq_sqrt hρ
    linear_combination (endρ d R)^2*Real.sin_sq_add_cos_sq θ+he
  unfold diskBack polar endX endY endZ
  dsimp only
  rw [H]

theorem diskEnd_potential (σ R θ : ℝ) (hR : 0<R) (hb : |eta d|<R^2) :
    diskPotential d σ (polar (endρ d R) θ)=endPotential d σ R θ := by
  unfold diskPotential
  rw [diskEnd_eq d σ R θ hR hb]
  rfl

theorem ringEnd_eq (σ m R θ : ℝ) (hσ : σ^2=1) (_hR : 0<R) (hb : |eta d|<R^2)
    (hm : 0<m+endX d σ R) :
    ringBack (eta d) m (polar (m+endX d σ R) θ)=(endX d σ R,endY d R θ,endZ d R θ) := by
  have he : (endX d σ R)^2+eta d=(R^2+eta d)/2 := by
    unfold endX
    rw [mul_pow,hσ,one_mul,Real.sq_sqrt (by linarith [le_abs_self (eta d)])]
    ring
  unfold ringBack
  rw [polar_rad _ _ hm.le,show m+endX d σ R-m=endX d σ R by ring]
  dsimp only
  rw [he]
  unfold polar endY endZ endρ
  apply Prod.ext
  · rfl
  apply Prod.ext <;> dsimp only
  all_goals field_simp [hm.ne']

theorem ringEnd_potential (σ m R θ : ℝ) (hσ : σ^2=1) (hR : 0<R) (hb : |eta d|<R^2)
    (hm : 0<m+endX d σ R) :
    ringPotential d m (polar (m+endX d σ R) θ)=endPotential d σ R θ := by
  unfold ringPotential
  rw [ringEnd_eq d σ m R θ hσ hR hb hm]
  rfl

end
end MultiplicationBudget.ARealIndexLocal
