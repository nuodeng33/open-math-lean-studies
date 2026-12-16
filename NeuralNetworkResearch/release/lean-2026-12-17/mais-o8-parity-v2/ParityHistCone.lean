import ParityHistGraph
/-! One-step differential tests. A weighted longitudinal direction makes
the inverse base expansion as close to 1 as required. All inequalities
are local in the incoming slope; no full-history determinant is an input. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open Real

def smallSlope (M : ℝ) (A : Slope) (e : ℝ) : Prop :=
  ∀ v : Base, |A v| ≤ e * max (M * |v.1|) ‖v.2‖

theorem small_zero {M e : ℝ} (he : 0 ≤ e) : smallSlope M 0 e := by
  intro v
  simp only [ContinuousLinearMap.zero_apply,abs_zero]
  exact mul_nonneg he ((norm_nonneg _).trans (le_max_right _ _))

structure Cone (D : Dynamics ι) where
  P : ι → Row → Tangent
  M : ℝ
  H : ℝ
  K : ℝ
  hH : 0 ≤ H
  hK : 0 ≤ K
  scale : D.ρ ≤ D.θ
  contraction : D.θ < 1
  diff : ∀ a u, u ∈ slab D → HasFDerivAt (image D a) (P a u) u
  invertible : ∀ a u, u ∈ slab D → ∀ A, smallSlope M A (H*D.R) →
    (base (P a u) A).det ≠ 0
  flat : ∀ a v, v ∈ slab D → v.1 = 0 →
    (P a v).comp (graph 0) = (graph 0).comp (base (P a v) 0)
  advance : ∀ a u, u ∈ slab D → ∀ t ∈ Set.Icc u.1 D.R, ∀ A, smallSlope M A (H*t) →
    ∃ A', (P a u).comp (graph A) = (graph A').comp (base (P a u) A) ∧
      smallSlope M A' (H*(t*D.θ))
  lip : ∀ a u v, u ∈ slab D → v ∈ slab D → v.1 = 0 →
    ∀ t ∈ Set.Icc u.1 D.R, ∀ A, smallSlope M A (H*t) →
    |log (base (P a u) A).det - log (base (P a v) 0).det| ≤ K * (dist u v + H*t)

variable {C κ : ℝ}

theorem small_mono {M e e' : ℝ} {A : Slope} (h : smallSlope M A e) (h' : e ≤ e') :
    smallSlope M A e' := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right h' ((norm_nonneg _).trans (le_max_right _ _)))

def widthConst (D : Dynamics ι) (C κ : ℝ) := 1+D.A*D.R+coeff D C κ

theorem width_nn (c : InverseControl D C κ) : 0 ≤ widthConst D C κ := by
  have h := add_nonneg zero_le_one (mul_nonneg D.hA D.hR.le)
  exact add_nonneg h (div_nonneg (mul_nonneg c.hC h)
    (sub_nonneg.mpr ((mul_le_of_le_one_right c.h0 D.hρ1.le).trans c.h1.le)))

theorem path_dist (L : Local D) (c : InverseControl D C κ)
    (e : EndData D r s y) {x : ListOf n} (h : path D w r s y x) (h' : path D w 0 s y z)
    (i : Fin (n+1)) : dist (x i) (z i) ≤ widthConst D C κ * bound D r i.val := by
  rw [Prod.dist_eq,Prod.dist_eq,(path_zero L (zero_end e) h' i).1,
    (path_zero L (zero_end e) h' i).2]
  have hb := (drift_lip e (path_bounds L e h i))
  have hx := transverse_shadow L c e h h' i
  unfold widthConst
  rw [add_mul]
  have t := add_le_add hb hx
  have hr : 0 ≤ dist (x i).1 0 := dist_nonneg
  have hs : 0 ≤ dist (x i).2.1 s := dist_nonneg
  have hu : 0 ≤ dist (x i).2.2 (z i).2.2 := dist_nonneg
  exact max_le (by linarith only [t,hs,hu]) (max_le
    (by linarith only [t,hr,hu]) (by linarith only [t,hr,hs]))

def scaleAt (G : Cone D) (r : ℝ) (j : ℕ) := r*D.θ^j
theorem scale_bounds (G : Cone D) (e : EndData D r s y) (i : ℕ) :
    bound D r i ≤ scaleAt G r i ∧ scaleAt G r i ≤ D.R :=
  ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.hρ G.scale _) e.hr.1,
    (mul_le_of_le_one_right e.hr.1 (pow_le_one₀ D.ht.le G.contraction.le)).trans e.hr.2⟩

def stepPrice (G : Cone D) (C κ : ℝ) := G.K * (widthConst D C κ + G.H)

theorem step_estimate (L : Local D) (G : Cone D) (c : InverseControl D C κ)
    (e : EndData D r s y) {x : ListOf n} (h : path D w r s y x) (h' : path D w 0 s y z)
    (i : Fin (n+1)) (a : ι) {A : Slope} (ha : smallSlope G.M A (G.H * scaleAt G r i.val)) :
    |log (base (G.P a (x i)) A).det - log (base (G.P a (z i)) 0).det| ≤
      stepPrice G C κ * scaleAt G r i.val := by
  obtain ⟨hb,hu⟩ := scale_bounds G e i.val
  have hz := (path_zero L (zero_end e) h' i).1
  refine (G.lip a _ _ (h.1 i) (h'.1 i) hz _
    ⟨(path_bounds L e h i).1.2.trans hb,hu⟩ A ha).trans ?_
  unfold stepPrice
  rw [mul_assoc G.K,add_mul (widthConst _ _ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    ((path_dist L c e h h' i).trans (mul_le_mul_of_nonneg_left hb (width_nn c))) _) G.hK

end MAIS.CoinLine.Parity.History

