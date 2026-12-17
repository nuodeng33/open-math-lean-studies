module

public import MAISDecayBregman

@[expose] public section

/-! Every component of the log probability residual is locally bounded
by the square root of the full-table Bregman gap, even with no gauge
chosen for the logits. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set Asymptotics

variable {G : Type*} [Fintype G] [Group G]
abbrev Scores (G : Type*) := G → G → G → ℝ

def dataCost (u : Scores G) := tableMean (fun a b => crossEntropy (u a b) (a*b))
def dataGrad (u v : Scores G) := tableMean (fun a b => rowDelta (u a b) (v a b) (a*b))
def dataGap (u v : Scores G) := dataCost v - dataCost u - dataGrad u (v-u)

theorem dataGap_table (u v : Scores G) :
    dataGap u v = tableMean (fun a b => rowGap (u a b) (v a b) (a*b)) := by
  simp only [dataGap,dataCost,dataGrad,rowGap,tableMean,Finset.sum_sub_distrib,sub_div,Pi.sub_apply]

theorem dataGap_nonneg (u v : Scores G) : 0 ≤ dataGap u v := by
  rw [dataGap_table]
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => rowGap_nonneg _ _ _) (sq_nonneg _)

theorem dataGap_upper (u v : Scores G) :
    dataCost v - dataCost u ≤ dataGrad v (v-u) := by
  unfold dataCost dataGrad tableMean
  rw [← sub_div,← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ => rowGap_upper _ _ _

theorem dataGrad_add (u v w : Scores G) :
    dataGrad u (v+w) = dataGrad u v + dataGrad u w := by
  simp only [dataGrad,rowDelta,tableMean,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]
  simp_rw [show ∀ a b x y : ℝ, a+b-(x+y) = a-x+(b-y) by intros; ring,
    Finset.sum_add_distrib,add_div]

theorem dataGrad_sub (u v w : Scores G) :
    dataGrad u (v-w) = dataGrad u v - dataGrad u w := by
  rw [eq_sub_iff_add_eq,← dataGrad_add,sub_add_cancel]

theorem dataGap_single (u v : Scores G) (a b : G) :
    rowGap (u a b) (v a b) (a*b) ≤ dataGap u v * (Fintype.card G:ℝ)^2 := by
  rw [dataGap_table,tableMean,div_mul_cancel₀ _ (by positivity)]
  exact (Finset.single_le_sum (f:=fun d => rowGap (u a d) (v a d) (a*d))
    (fun _ _ => rowGap_nonneg _ _ _) (Finset.mem_univ b)).trans (Finset.single_le_sum
      (f:=fun c => ∑ d, rowGap (u c d) (v c d) (c*d)) (fun _ _ =>
        Finset.sum_nonneg fun _ _ => rowGap_nonneg _ _ _) (Finset.mem_univ a))

variable {X : Type*} {l : Filter X}

theorem controlled_sq {f g : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᶠ x in l, f x ^ 2 ≤ c * g x) :
    f =O[l] (fun x => Real.sqrt (g x)) := by
  apply IsBigO.of_bound (Real.sqrt c)
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    (Real.sqrt_nonneg _), ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt hx

theorem gap_control {u : Scores G} {v : X → Scores G} {g : X → ℝ}
    (h : Tendsto v l (𝓝 u)) (hb : ∀ᶠ x in l, dataGap u (v x) ≤ g x) :
    (fun x a b => shifted (u a b) (v x a b)) =O[l] (fun x => Real.sqrt (g x)) := by
  refine isBigO_pi.mpr fun a => isBigO_pi.mpr fun b => isBigO_pi.mpr fun c => ?_
  have ht : Tendsto (fun x => shifted (u a b) (v x a b) c) l (𝓝 0) := by
    have hh := (continuous_apply c).continuousAt.tendsto.comp
      ((continuous_shifted (u a b)).continuousAt.tendsto.comp
        ((continuous_apply b).continuousAt.tendsto.comp ((continuous_apply a).continuousAt.tendsto.comp h)))
    simpa only [Function.comp_def, shifted_self,Pi.zero_apply] using hh
  apply controlled_sq (c:= 4 * rowMass (u a b) * (Fintype.card G:ℝ)^2 / Real.exp (u a b c))
  · have hr := rowMass_pos (u a b)
    positivity
  filter_upwards [hb,ht.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with x hx hc
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),mul_comm _ (Real.exp _),mul_assoc]
  apply (rowGap_lower _ _ (a*b) c hc.le).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (rowMass_pos _).le)
  rw [mul_comm _ (g x)]
  exact (dataGap_single _ _ a b).trans (mul_le_mul_of_nonneg_right hx (sq_nonneg _))

#print axioms dataGap_upper
#print axioms gap_control
end
end MAIS.Decay
