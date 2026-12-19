module

public import HallTest
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

variable {u v : Dir E} {ε δ : ℝ}

def wedge (u v : Dir E) (δ : ℝ) : Set E :=
  {x | ∃ a b : ℝ, δ ≤ a ∧ δ ≤ b ∧ x = a • (u : E) + b • (v : E)}

theorem wedge_nonempty (u v : Dir E) (δ : ℝ) : (wedge u v δ).Nonempty :=
  ⟨_,δ,δ,le_rfl,le_rfl,rfl⟩

private theorem wedge_same (u : Dir E) (δ : ℝ) : IsClosed (wedge u u δ) := by
  have he : wedge u u δ = {x : E | 2*δ ≤ ⟪x,(u:E)⟫} ∩ {x | x = ⟪x,(u:E)⟫ • (u:E)} := by
    ext x
    simp only [wedge, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      simp only [← add_smul,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one]
      exact ⟨by linarith,trivial⟩
    rintro ⟨ha,hb⟩
    exact ⟨_,δ,show δ ≤ ⟪x,(u:E)⟫ - δ by linarith,le_rfl,
      by rw [← add_smul,sub_add_cancel]; exact hb⟩
  rw [he]
  exact (isClosed_le continuous_const (continuous_id.inner continuous_const)).inter
    (isClosed_eq continuous_id ((continuous_id.inner continuous_const).smul continuous_const))

private theorem wedge_antipodal (ha : (u:E) = -(v:E)) (δ : ℝ) : IsClosed (wedge u v δ) := by
  have he : wedge u v δ = {x | x = ⟪x,(v:E)⟫ • (v:E)} := by
    ext x
    simp only [wedge, mem_setOf_eq,ha,smul_neg,← neg_smul,← add_smul]
    constructor
    · rintro ⟨a,b,_,_,rfl⟩
      simp [real_inner_smul_left, real_inner_self_eq_norm_sq]
    intro hx
    let t := ⟪x,(v:E)⟫
    refine ⟨δ + |t|, δ + |t| + t, le_add_of_nonneg_right (abs_nonneg _),
      by linarith [neg_le_abs t], ?_⟩
    rw [show -(δ + |t|) + (δ + |t| + t) = t by ring]
    exact hx
  rw [he]
  exact isClosed_eq continuous_id ((continuous_id.inner continuous_const).smul continuous_const)

private def alpha (u v : Dir E) (x : E) :=
  (⟪x,(u:E)⟫ - ⟪(u:E),(v:E)⟫ * ⟪x,(v:E)⟫) / (1 - ⟪(u:E),(v:E)⟫^2)

private theorem alpha_eval (h : 1 - ⟪(u:E),(v:E)⟫^2 ≠ 0) (a b : ℝ) :
    alpha u v (a • (u:E) + b • (v:E)) = a := by
  rw [alpha, div_eq_iff h]
  simp only [inner_add_left, real_inner_smul_left,real_inner_self_eq_norm_sq,
    unit_norm,real_inner_comm (u:E) (v:E)]
  ring

theorem wedge_closed (u v : Dir E) (δ : ℝ) : IsClosed (wedge u v δ) := by
  by_cases h : 1 - ⟪(u:E),(v:E)⟫^2 = 0
  · have hp : (1 - ⟪(u:E),(v:E)⟫) * (1 + ⟪(u:E),(v:E)⟫) = 0 := by linarith
    rcases mul_eq_zero.mp hp with h|h
    · have he : u = v := by
        apply Subtype.ext
        apply sub_eq_zero.mp
        apply norm_eq_zero.mp
        have hn := norm_sub_sq_real (u:E) (v:E)
        rw [unit_norm,unit_norm] at hn
        nlinarith
      rw [he]
      exact wedge_same v δ
    apply wedge_antipodal
    apply eq_neg_iff_add_eq_zero.mpr
    apply norm_eq_zero.mp
    have hn := norm_add_sq_real (u:E) (v:E)
    rw [unit_norm,unit_norm] at hn
    nlinarith
  have h' : 1 - ⟪(v:E),(u:E)⟫^2 ≠ 0 := by rwa [real_inner_comm]
  have hc (u v : Dir E) : Continuous (alpha u v) := by unfold alpha; fun_prop
  have he : wedge u v δ = ({x | δ ≤ alpha u v x} ∩ {x | δ ≤ alpha v u x}) ∩
      {x | x = alpha u v x • (u:E) + alpha v u x • (v:E)} := by
    ext x
    simp only [wedge, mem_setOf_eq,mem_inter_iff]
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      have hb' : alpha v u (a • (u:E) + b • (v:E)) = b := by
        rw [add_comm,alpha_eval h']
      rw [alpha_eval h,hb']
      exact ⟨⟨ha,hb⟩,rfl⟩
    rintro ⟨⟨ha,hb⟩,he⟩
    exact ⟨_,_,ha,hb,he⟩
  rw [he]
  exact ((isClosed_le continuous_const (hc u v)).inter (isClosed_le continuous_const (hc v u))).inter
    (isClosed_eq continuous_id (((hc u v).smul continuous_const).add ((hc v u).smul continuous_const)))

def Q (u v w : Dir E) (ε δ : ℝ) :=
  max (Metric.infDist (w:E) (wedge u v δ) - ε)
    (max (⟪(w:E),(u:E)⟫ - 1 + δ) (⟪(w:E),(v:E)⟫ - 1 + δ))

def Merges (u v w : Dir E) (ε δ : ℝ) :=
  (∃ a b : ℝ, δ ≤ a ∧ δ ≤ b ∧ dist (w:E) (a • (u:E) + b • (v:E)) ≤ ε) ∧
    ⟪(w:E),(u:E)⟫ ≤ 1 - δ ∧ ⟪(w:E),(v:E)⟫ ≤ 1 - δ

theorem q_test [FiniteDimensional ℝ E] (u v w : Dir E) (ε δ : ℝ) :
    Q u v w ε δ ≤ 0 ↔ Merges u v w ε δ := by
  rw [Q, max_le_iff, max_le_iff,sub_nonpos,Merges]
  constructor
  · rintro ⟨hs,h,h'⟩
    obtain ⟨x,⟨a,b,ha,hb,rfl⟩,he⟩ := (wedge_closed u v δ).exists_infDist_eq_dist
      (wedge_nonempty u v δ) (w:E)
    exact ⟨⟨a,b,ha,hb,he.symm.trans_le hs⟩,by linarith,by linarith⟩
  rintro ⟨⟨a,b,ha,hb,hs⟩,h,h'⟩
  exact ⟨(Metric.infDist_le_dist_of_mem (x := (w:E)) (s := wedge u v δ) (y := a • (u:E) + b • (v:E)) ⟨a,b,ha,hb,rfl⟩).trans hs,by linarith,by linarith⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

def LiveMerge (lam : ℝ) (μ : Measure E) (V U : Dict E m) (ε δ : ℝ) :=
  ∃ j, Live lam μ U j ∧ ∃ i k, i < k ∧ Merges (V i) (V k) (U j) ε δ

theorem finite_merge [FiniteDimensional ℝ E] [Nonempty (Dir E)] {A : Finset (Dir E)}
    (hl : 0 < lam) (hμ : Moment μ) (ha : ActiveRays lam μ A) (hm : A.card ≤ m)
    (V : Dict E m) (ε δ : ℝ) :
    (∀ U, Optimal lam μ U → LiveMerge lam μ V U ε δ) ↔
      ∃ w ∈ A, ∃ i k, i < k ∧ Q (V i) (V k) w ε δ ≤ 0 := by
  obtain ⟨⟨U,hU,_⟩,h⟩ := finite_activity hl hμ ha hm
  constructor
  · intro hq
    obtain ⟨j,hj,i,k,hik,hq⟩ := hq U hU
    exact ⟨_,((h U).2 hU).2 j |>.mp hj, i,k,hik,(q_test _ _ _ _ _).mpr hq⟩
  rintro ⟨w,hw,i,k,hik,hq⟩ W hW
  obtain ⟨j,rfl⟩ := (h W).1.mp hW w hw
  exact ⟨j,(((h W).2 hW).2 j).mpr hw,i,k,hik,(q_test _ _ _ _ _).mp hq⟩

#print axioms finite_merge
end Dictionary
