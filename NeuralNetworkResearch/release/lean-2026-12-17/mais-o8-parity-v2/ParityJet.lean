import ParityClock
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter
open scoped Topology

def jet (S : State) (D : Hidden) (i : Site) :=
  flow S i * (if 0 < g (u S) i then g D i else 0)

theorem jet_step (U : Hidden) (η : ℝ) (S : State)  :
    dot U (u (update L eps η S)) - dot U (u S) =
      η * a S * ∑ i : Site, jet S U i := by
  let I := live L (u S)
  let D0 := ∑ i ∈ I, flow S i
  let D1 := ∑ i ∈ I, flow S i * (p i:ℝ)
  let D2 := ∑ i ∈ I, flow S i * (c i:ℝ)
  have h1 : (∑ i : Site, jet S U i) = ∑ i ∈ I, flow S i * g U i := by
    unfold I live MAIS.O8PureMask.active
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    unfold jet
    rw [mul_ite,mul_zero]
  have h2 : (∑ i ∈ I, flow S i * g U i) = U.1*D0 + U.2.1*D1 + U.2.2*D2 := by
    unfold D0 D1 D2
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [g,gate,x]
    ring
  rw [h1,h2]
  change U.1*((u S).1+η*a S*D0) + U.2.1*((u S).2.1+η*a S*D1) +
    U.2.2*((u S).2.2+η*a S*D2) - dot U (u S) = _
  unfold dot
  ring


def Edge (S X : State) (T : ℝ) :=
  ∀ i : Site,
    |(if 0 < g (u S) i then g (u X) i else 0) - max (g (u X) i) 0| ≤ 2000000*(margin*T)

attribute [local irreducible] live

theorem edge {S X V : State} {T : ℝ} (h : live L (u V) = live L (u S))
    (hp : ∀ i : Site, |g (u X) i - g (u V) i| ≤ 2000000*(margin*T)) :
    Edge S X T := by
  intro i
  have hm : 0 < g (u V) i ↔ 0 < g (u S) i := by
    rw [←mem_live,←mem_live,h]
  apply le_trans _ (hp i)
  rw [abs_le]
  have h1 := le_abs_self (g (u X) i - g (u V) i)
  have h2 := neg_le_abs (g (u X) i - g (u V) i)
  have h3 := abs_nonneg (g (u X) i - g (u V) i)
  by_cases hv : 0 < g (u V) i
  · rw [if_pos (hm.mp hv),max_def];split <;> constructor <;> linarith
  · rw [if_neg (mt hm.mpr hv),max_def];split <;> constructor <;> linarith

private theorem scalar_jet (r w x y T : ℝ) (s : Prop) [Decidable s]
    (hw : 0 ≤ w) (hr : |r-w/2| ≤ margin*w) (ht : 0 ≤ T)
    (hx : |(if s then x else 0) - max x 0| ≤ 2000000*(margin*T))
    (hy : |(if s then y else 0) - max y 0| ≤ 2000000*(margin*T))
    (hd : |y-x| ≤ 2000000 * T) :
    |r*(if s then y-x else 0) - w/2*(max y 0 - max x 0)| ≤ w*(4000000*margin*T) := by
  let D := if s then y-x else 0
  have hD : |D| ≤ 2000000 * T := by unfold D;split;exact hd;rw [abs_zero];positivity
  have he : |D-(max y 0-max x 0)| ≤ 4000000*(margin*T) := by
    have hs : D-(max y 0-max x 0) = ((if s then y else 0)-max y 0) -
        ((if s then x else 0)-max x 0) := by unfold D;split <;> ring
    rw [hs]
    linarith [abs_sub ((if s then y else 0)-max y 0) ((if s then x else 0)-max x 0)]
  change |r*D - _| ≤ _
  rw [show r*D-w/2*(max y 0-max x 0) = (r-w/2)*D + w/2*(D-(max y 0-max x 0)) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ w/2 by positivity)]
  linarith [mul_le_mul hr hD (abs_nonneg _) (mul_nonneg margin_pos.le hw),
    mul_le_mul_of_nonneg_left he hw]

theorem jet_est {S X Y : State} {T : ℝ} (ht : 0 ≤ T)
    (hf : Flight S) (hx : Edge S X T) (hy : Edge S Y T)
    (hd : ∀ i : Site, |g (u Y) i - g (u X) i| ≤ 2000000 * T) :
    |(∑ i : Site, jet S (u Y-u X) i) - (grad0 Y-grad0 X)| ≤ 4000000*margin*T := by
  rw [grad0,grad0,←sum_sub_distrib,←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b:=∑ i : Site, weight eps i * (4000000*margin*T))
  · apply sum_le_sum
    intro i _
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
    have eq : g (u Y-u X) i = g (u Y) i-g (u X) i := by
      simp only [g,gate,Prod.fst_sub,Prod.snd_sub]
      ring
    unfold jet flow xlinear
    rw [eq,←mul_sub,mul_right_comm (Mixed.residual eps S i),mul_right_comm (weight eps i/2),
      ←sub_mul,abs_mul,abs_label,mul_one]
    exact scalar_jet _ _ _ _ _ _ hw.le (hf.2 i) ht (hx i) (hy i) (hd i)
  · rw [←sum_mul,total_weight (by decide : 0 < L),one_mul]

end MAIS.CoinLine.Parity
