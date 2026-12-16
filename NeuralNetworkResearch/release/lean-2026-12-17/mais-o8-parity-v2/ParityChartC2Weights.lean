import ParityChartC2Base
import ParityHistShadow

/-! # Weights for the true longitudinal and amplitude coupling of the finite histories. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem chart_weights_exist {ρ κ C : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ<1)
    (hκ : 0 ≤ κ) (hκ' : κ<1) (hC : 0 ≤ C) :
    ∃ θ k w ε : ℝ, ρ<θ ∧ θ<1 ∧ 0<θ ∧ θ<k ∧ k<1 ∧
      0<w ∧ w≤1 ∧ 0<ε ∧ ρ*w+ε≤w*(k*θ) ∧ ε≤w*(k-θ) ∧
      2*C*w+κ*θ≤k := by
  let θ := (1+ρ)/2
  have ht : 0 < θ := by dsimp [θ]; linarith
  have ht' : ρ < θ := by dsimp [θ]; linarith
  have hk0 : max θ (ρ/θ) < 1 := max_lt (by dsimp [θ]; linarith) ((div_lt_one ht).2 ht')
  let k := (1+max θ (ρ/θ))/2
  have hkt : θ < k := by dsimp [k]; linarith [le_max_left θ (ρ/θ)]
  have hk1 : k < 1 := by dsimp [k]; linarith
  have hkr : ρ < k*θ := (div_lt_iff₀ ht).1 (by dsimp [k]; linarith [le_max_right θ (ρ/θ)])
  have hm : 0 < k-κ*θ := sub_pos.mpr
    ((mul_lt_mul_of_pos_right hκ' ht).trans_le (by simpa using hkt.le))
  let w := min 1 ((k-κ*θ)/(2*(C+1)))
  have hc1 : 0 < 2*(C+1) := by linarith
  have hw : 0 < w := lt_min (by norm_num) (div_pos hm hc1)
  have hw1 : w ≤ 1 := min_le_left _ _
  have hw2 : 2*C*w+κ*θ ≤ k := by
    have h1 := (le_div_iff₀ hc1).mp (show w ≤ (k-κ*θ)/(2*(C+1)) from min_le_right _ _)
    nlinarith [hw.le]
  let ε := min (w*(k*θ-ρ)) (w*(k-θ))/2
  have he : 0 < ε := by
    exact div_pos (lt_min (mul_pos hw (sub_pos.mpr hkr)) (mul_pos hw (sub_pos.mpr hkt))) (by norm_num)
  have he1 : ε ≤ w*(k*θ-ρ) := by
    have hh := min_le_left (w*(k*θ-ρ)) (w*(k-θ))
    dsimp only [ε] at he ⊢
    linarith
  have he2 : ε ≤ w*(k-θ) := by
    have hh := min_le_right (w*(k*θ-ρ)) (w*(k-θ))
    dsimp only [ε] at he ⊢
    linarith
  exact ⟨θ,k,w,ε,ht',by dsimp [θ]; linarith,ht,hkt,hk1,hw,hw1,he,by nlinarith,he2,hw2⟩

theorem history_base_weights {ι : Type} {D : Dynamics ι} {a : ι} {u v : History.Row} {M ε : ℝ}
    (hw1 : D.w ≤ 1) (he : 0 ≤ ε)
    (ha : D.ρ*D.w+ε ≤ D.w*(D.k*D.θ)) (hb : ε ≤ D.w*(D.k-D.θ))
    (hR : dist (D.rad a u) (D.rad a v) ≤ D.ρ*dist u.1 v.1+ε*dist u v)
    (hS : dist (D.drift a u) (D.drift a v) ≤ ε*dist u v)
    (h : close D.w M u v) :
    dist (D.rad a u) (D.rad a v) ≤ D.w*(D.k*(M*D.θ)) ∧
    dist (D.drift a u) (D.drift a v) ≤ D.w*((D.k-D.θ)*M) := by
  have hM : 0 ≤ M := dist_nonneg.trans h.2.2
  have hm : D.w*M ≤ M := mul_le_of_le_one_left hM hw1
  have hdist : dist u v ≤ M := by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_le (h.1.trans hm) (max_le (h.2.1.trans hm) h.2.2)
  constructor
  · refine hR.trans ((add_le_add (mul_le_mul_of_nonneg_left h.1 D.hρ)
      (mul_le_mul_of_nonneg_left hdist he)).trans ?_)
    have hh := mul_le_mul_of_nonneg_right ha hM
    linarith [show D.ρ*(D.w*M)+ε*M = (D.ρ*D.w+ε)*M by ring,
      show D.w*(D.k*(M*D.θ)) = (D.w*(D.k*D.θ))*M by ring]
  · refine hS.trans ((mul_le_mul_of_nonneg_left hdist he).trans ?_)
    exact (mul_le_mul_of_nonneg_right hb hM).trans_eq (by ring)

theorem history_inverse_weights {ι : Type} {D : Dynamics ι} {C κ M : ℝ}
    (c : InverseControl D C κ) (hW : 2*C*D.w+κ*D.θ ≤ D.k)
    (a : ι) {u v : History.Row} (hu : u ∈ slab D) (hv : v ∈ slab D)
    (hr : dist u.1 v.1 ≤ D.w*M) (hs : dist u.2.1 v.2.1 ≤ D.w*M)
    (hx : dist u.2.2 v.2.2 ≤ M*D.θ) :
    dist (D.inv a u) (D.inv a v) ≤ D.k*M := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left (dist_nonneg.trans hx) D.ht
  refine (c.lip a u v hu hv).trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add hr hs) c.hC)
    (mul_le_mul_of_nonneg_left hx c.h0)).trans ?_)
  exact (show C*(D.w*M+D.w*M)+κ*(M*D.θ) = (2*C*D.w+κ*D.θ)*M by ring).le.trans
    (mul_le_mul_of_nonneg_right hW hM)

#print axioms chart_weights_exist
#print axioms history_base_weights
#print axioms history_inverse_weights


end MAIS.CoinLine.ParityChart
