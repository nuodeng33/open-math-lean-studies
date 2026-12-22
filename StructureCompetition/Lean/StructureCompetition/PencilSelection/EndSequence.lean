module

public import StructureCompetition.PencilSelection.RayLimit

/-!
# Actual sequences at a selected root

PENCIL-SELECTION.md (3). The limit is obtained with actual finite
product pairs. The positions have a prescribed finite limit and
an unbounded separation, all before taking the quotient by V.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem approach_pairs (v : Pair) (H : ℕ → Pair → Prop)
    (h : ∀ n, ∀ U : Pair → Prop, (∀ᶠ p in 𝓝 v, U p) → ∃ p, U p ∧ H n p) :
    ∃ z : ℕ → Pair, Tendsto z atTop (𝓝 v) ∧ ∀ n, H n (z n) := by
  have h₁ (n : ℕ) : ∃ p, dist p v < 1/((n:ℝ)+1) ∧ H n p :=
    h n _ (Metric.ball_mem_nhds v (by positivity))
  choose z hz h₂ using h₁
  refine ⟨z,Metric.tendsto_nhds.mpr ?_,h₂⟩
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)] with n hn
  exact (hz n).trans hn

variable {D : Chart} {P : Prefix} {a τ : ℝ} {F G : ℝ[X]}

structure Matched (D : Chart) (P : Prefix) (τ : ℝ) (n : ℕ) (z : Pair) : Prop where
  guard : EndGuard D P τ z.1 z.2
  equation : D.remaining P τ z.1 z.2 = 0
  spread : (n:ℝ) < |z.1-1/D.other P z.1 z.2|

theorem GoodRoot.matching (h : GoodRoot D P a) (hh : P.h ≠ 0) (hd : a-τ ≠ 0) :
    ∃ z : ℕ → Pair, Tendsto z atTop (𝓝 (a,D.endRoot P τ a)) ∧
      ∀ n, Matched D P τ n (z n) := by
  apply approach_pairs
  intro n U hu
  obtain ⟨x,b,hu,hg,he,hs⟩ := h.pairs hh hd n hu
  exact ⟨(x,b),hu,hg,he,hs⟩

variable {z : ℕ → Pair}

theorem GoodRoot.inverse_limit (h : GoodRoot D P a) (hd : a-τ ≠ 0)
    (hz : Tendsto z atTop (𝓝 (a,D.endRoot P τ a)))
    (hm : ∀ n, Matched D P τ n (z n)) :
    Tendsto (fun n => D.inverseScale P τ (z n).1) atTop (𝓝[>] 0) := by
  have hx : Tendsto (fun n => (z n).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hz
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n =>
    div_pos (hm n).guard.first (sq_pos_of_ne_zero (hm n).guard.away)⟩
  have hp := (((fiber_p D P).tendsto _).comp hx).div ((hx.sub_const τ).pow 2)
    (pow_ne_zero _ hd)
  rw [h.root,zero_div] at hp
  exact hp

theorem GoodRoot.far_limit (h : GoodRoot D P a)
    (hz : Tendsto z atTop (𝓝 (a,D.endRoot P τ a)))
    (hm : ∀ n, Matched D P τ n (z n)) :
    Tendsto (fun n => (D.inverseScale P τ (z n).1)⁻¹ /
      (1/D.other P (z n).1 (z n).2-τ)) atTop (𝓝 ((a-τ)^2*D.endRoot P τ a)) := by
  have hx : Tendsto (fun n => (z n).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hz
  have hb : Tendsto (fun n => (z n).2) atTop (𝓝 (D.endRoot P τ a)) :=
    (continuous_snd.tendsto _).comp hz
  have hy := (other_continuous D P continuous_fst continuous_snd).tendsto _ |>.comp hz
  have hk := (tendsto_const_nhds (x := (1:ℝ))).sub (hy.const_mul τ)
  rw [h.other_zero,mul_zero,sub_zero] at hk
  have ht := (((hx.sub_const τ).pow 2).mul hb).div hk one_ne_zero
  rw [div_one] at ht
  refine ht.congr (fun n => ?_)
  have hp := (hm n).guard.first.ne'
  have hy' := (hm n).guard.second
  change ((z n).1-τ)^2*(z n).2/D.den P τ (z n).1 (z n).2 = _
  rw [Chart.inverseScale,Chart.den,show 1/D.other P (z n).1 (z n).2-τ =
      (1-τ*D.other P (z n).1 (z n).2)/D.other P (z n).1 (z n).2 by field_simp]
  rw [div_div_eq_mul_div,inv_div,div_mul_eq_mul_div]
  congr 1
  rw [Chart.other]
  field_simp

theorem GoodRoot.escape (h : GoodRoot D P a) (hh : P.h ≠ 0) (hd : a-τ ≠ 0)
    (hr : Realizes P F G D) :
    ∃ (s t M : ℕ → ℝ) (e : ℕ → ℝ[X]),
      Tendsto s atTop (𝓝 (a-τ)) ∧ Tendsto M atTop atTop ∧
      Tendsto (fun n => M n / t n) atTop (𝓝 ((a-τ)^2*D.endRoot P τ a)) ∧
      (a-τ)^2*D.endRoot P τ a ≠ 0 ∧
      CoeffLimit (fun n => C (M n)⁻¹ * e n) (D.ray P τ a) ∧
      D.ray P τ a ∉ P.V ∧
      ∀ n, 0 < M n ∧ D.shiftP P τ (s n)⁻¹ = (M n)⁻¹ ∧ e n ∈ P.D ∧
        (n:ℝ) < |s n-t n| ∧ mark P (F+C τ*G) (G+e n) (s n) ∧
        mark P (F+C τ*G) (G+e n) (t n) := by
  obtain ⟨z,hz,hm⟩ := h.matching hh hd
  have hx : Tendsto (fun n => (z n).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hz
  refine ⟨fun n => (z n).1-τ,fun n => 1/D.other P (z n).1 (z n).2-τ,
    fun n => (D.inverseScale P τ (z n).1)⁻¹,fun n => D.adjust P τ (z n).1 (z n).2,
    hx.sub_const τ,tendsto_inv_nhdsGT_zero.comp (h.inverse_limit hd hz hm),
    h.far_limit hz hm,mul_ne_zero (pow_ne_zero _ hd) (h.endRoot_ne hh hd),?_,
    h.ray_not_old hd,?_⟩
  · apply (h.ray_limit hd hz).congr
    exact Eventually.of_forall fun n => by simp only [inv_inv,(hm n).guard.adjust_scale]
  intro n
  have hg := (hm n).guard
  refine ⟨inv_pos.mpr (div_pos hg.first (sq_pos_of_ne_zero hg.away)),?_,
    adjust_mem _ _ _ _ _,?_,hg.adjusted hh (hm n).equation hr⟩
  · rw [inv_inv,inverseScale_eq _ _ hg.away]
  rw [sub_sub_sub_cancel_right]
  exact (hm n).spread

end
end StructureCompetition.PencilSelection
