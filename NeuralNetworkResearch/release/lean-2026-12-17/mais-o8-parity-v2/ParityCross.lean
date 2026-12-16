import ParitySecant

/-! The mixed secant at a limiting balanced endpoint, retaining all tied
    pre-step masks. A square identity excludes curvature two and larger. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def crossQ (η : ℝ) (U : Hidden) (S : State) := η * ∑ i : Site,
  weight eps i * max (g (u S) i) 0 * max (g U i) 0 *
    bend (label i * (a S * max (g (u S) i) 0))

theorem cross_limit {Y : ℕ → State} {U : Hidden} (η : ℝ)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    Tendsto (fun n => crossQ η U (Y n)) atTop (𝓝 (limitQ η U)) := by
  unfold crossQ limitQ
  rw [show η / 4 * (∑ i : Site, weight eps i * max (g U i) 0 ^ 2) =
      η * ∑ i : Site, weight eps i * max (g U i) 0 * max (g U i) 0 * (1/4) by
          rw [←sum_mul]
          simp_rw [sq,←mul_assoc (weight eps _) _ _]
          ring]
  apply Tendsto.const_mul
  apply tendsto_finset_sum
  intro i _
  have hm := (g_limit hu i).max (tendsto_const_nhds (x:=(0:ℝ)))
  have ht := (ha.mul hm).const_mul (label i)
  rw [zero_mul,mul_zero] at ht
  exact ((hm.const_mul _).mul_const _).mul (bend_zero.comp ht)

theorem crossed_projection (η : ℝ) {U : Hidden} {S : State} (hb : balanced U)
    (hn : Near U (u S)) :
    dot U (u (update L eps η S)) - dot U (u S) = - crossQ η U S * a S ^ 2 := by
  have h0 : (∑ i : Site, weight eps i * label i * max (g U i) 0 / 2) = 0 := by
    rw [← Finset.sum_div]
    unfold balanced at hb
    rw [hb,zero_div]
  have h1 : (∑ i : Site, flow S i * max (g U i) 0) =
      - a S * ∑ i : Site, weight eps i * max (g (u S) i) 0 * max (g U i) 0 *
        bend (label i * (a S * max (g (u S) i) 0)) := by
    rw [show (∑ i : Site, flow S i * max (g U i) 0) =
         (∑ i : Site, flow S i * max (g U i) 0) - (∑ i : Site, weight eps i * label i * max (g U i) 0 / 2) by rw [h0,sub_zero],
      ← sum_sub_distrib,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    let m := max (g (u S) i) 0
    let t := label i * (a S * m)
    have ht : label i * f S (x i) = t := by rw [f,Fin.sum_univ_one];rfl
    have hs : label i ^ 2 = 1 := by rw [← sq_abs,abs_label,one_pow]
    calc
      _ = -weight eps i * label i * max (g U i) 0 * (t * bend t) := by
        rw [bend_eq,flow,Mixed.residual,ht,decay]
        ring
      _ = (-a S * (weight eps i * m * max (g U i) 0 * bend t)) * label i ^ 2 := by
        unfold t; ring
      _ = _ := by rw [hs,mul_one]
  rw [project_step U _ _ hn,h1,crossQ]
  ring

def distSq (U : Hidden) (S : State) := size (u S-U) + (a S)^2

theorem energy_exact (η : ℝ) {U : Hidden} {S : State} (hb : balanced U)
    (hn : Near U (u S)) :
    distSq U (update L eps η S) - distSq U S =
      size (u (update L eps η S)-u S) + (a S + a (update L eps η S))^2 +
        (2 * crossQ η U S - 4) * (a S)^2 := by
  have h1 := cancellation η S
  have h2 := crossed_projection η hb hn
  simp only [distSq,size,dot,Prod.fst_sub,Prod.snd_sub] at h2 ⊢
  linear_combination 2*h1 - 2*h2

end MAIS.CoinLine.Parity
