module

public import LogRank.FacetFlowProgress
public import LogRank.HalveFlow

/-! Update one contraction while the other inverse and every surviving label remain fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {z : Y → Z → ℝ} {Q F : Matrix Z (H × L) ℝ}

open HalveFlow PaneFlow

variable {p q : Pair H L} {i : Y}

variable {d g n : ℕ} {M : Y → Matrix H (Fin n) ℝ} {N : Y → Matrix L (Fin n) ℝ}
    {r : Y → ℝ}

def advances (K : ℕ) (x : Y → H → ℝ) (y : Y → L → ℝ) (z : Y → Z → ℝ)
    (F : Matrix Z (H × L) ℝ) (p : Pair H L) (V : Finset Y) (u : ℝ) : Prop :=
  ∃ q : Pair H L, (∀ i ∈ V, test q.W (x i) ≤ test p.W (x i) + 5*u/(K:ℝ)^4) ∧
    (∀ i ∈ V, test q.R (y i) ≤ test p.R (y i) + 5*u/(K:ℝ)^4) ∧
    ∀ i ∈ V, lower K F z p q i u

theorem short_mul {A B : Matrix H H ℝ} (ha : Contractive A) (hb : Contractive B) :
    Contractive (A * B) := by
  intro w
  rw [test,← mulVec_mulVec]
  exact (ha _).trans (hb w)

theorem cool_left {P : Matrix H H ℝ} (y : Y → L → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hg : ∀ i ∈ V, Good K (p.act F (z i)) n a (M i) (N i) (r i))
    (hp : Contractive P) (h : ∀ i ∈ V,
      u/2 ≤ Angle.mass (P * p.Cᵀ * M i) ∧ test P (x i) ≤ 5*u/(K:ℝ)^4) :
    advances K x y z F p V u := by
  obtain ⟨A,W,ha,hw,hv⟩ := HalveFlow.shrink p.hc p.hw hp
  let q : Pair H L := ⟨A*p.C,p.D,W,p.R,short_mul ha.1 p.hc,p.hd,hw,p.hr⟩
  refine ⟨q,fun j hj => (hv _).trans (add_le_add le_rfl (h j hj).2),
    fun j _ => le_add_of_nonneg_right (by positivity),?_⟩
  intro j hj
  have hi := hg j hj
  have he := (mul_le_mul_of_nonneg_left (h j hj).1 hi.pp.le).trans (hi.left _ _ ha)
  have hw' : q.act F (z j) = A * p.act F (z j) := by simp only [Pair.act,q,Matrix.mul_assoc]
  have hx := mul_nonneg hi.pp.le (div_nonneg hu (by norm_num : (0:ℝ) ≤ 2))
  rw [lower,hw']
  linarith only [he,hx]

theorem cool_right {P : Matrix L L ℝ} (x : Y → H → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hg : ∀ i ∈ V, Good K (p.act F (z i)) n a (M i) (N i) (r i))
    (hp : Contractive P) (h : ∀ i ∈ V,
      u/2 ≤ Angle.mass (P * p.Dᵀ * N i) ∧ test P (y i) ≤ 5*u/(K:ℝ)^4) :
    advances K x y z F p V u := by
  obtain ⟨A,R,ha,hr,hv⟩ := HalveFlow.shrink p.hd p.hr hp
  let q : Pair H L := ⟨p.C,A*p.D,p.W,R,p.hc,short_mul ha.1 p.hd,p.hw,hr⟩
  refine ⟨q,fun j _ => le_add_of_nonneg_right (by positivity),
    fun j hj => (hv _).trans (add_le_add le_rfl (h j hj).2),?_⟩
  intro j hj
  have hi := hg j hj
  have he := (mul_le_mul_of_nonneg_left (h j hj).1 hi.pp.le).trans (hi.right _ _ ha)
  have hw : q.act F (z j) = p.act F (z j) * Aᵀ := by
    simp only [Pair.act,q,transpose_mul,Matrix.mul_assoc]
  rw [lower,hw]
  exact he

end LogRank.FacetFlow
