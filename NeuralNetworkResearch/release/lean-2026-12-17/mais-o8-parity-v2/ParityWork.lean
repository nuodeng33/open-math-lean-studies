import ParityEnvelope

noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def drive (r z : ℝ) := r * decay (r*z)
def work (S V X : State) := ∑ i : Site, weight eps i * drive (a S) (inputZ S i) *
  (inputZ X i-inputZ V i)
def J (η : ℝ) (S : State) := work S S (update L eps η S)
variable {k b η D : ℝ} {S X V : State}

theorem drive_close (x y z t : ℝ) :
    |drive x z-drive y t| ≤ 2*|x-y| + y^2*|z-t| := by
  refine (abs_sub_le (drive x z) (drive y z) (drive y t)).trans (add_le_add (lip_drive x y z) ?_)
  unfold drive
  rw [←mul_sub,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (lip_decay _ _) (abs_nonneg _))
  rw [←mul_sub,abs_mul,←mul_assoc,←sq,sq_abs]

theorem drive_bound (x z : ℝ) : |drive x z| ≤ |x| := by
  rw [drive,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (decay_unit _)

theorem inputZ_close (X V : State) (i : Site) :
    |inputZ X i-inputZ V i| ≤ |g (u X) i - g (u V) i| := by
  rw [inputZ,inputZ,←mul_sub,abs_mul,abs_label,one_mul]
  exact clamp_close _ _

theorem inputZ_move (he : 0 < η) (S : State) (i : Site) :
    |inputZ (update L eps η S) i-inputZ S i| ≤ 2000000*τ η S := by
  apply le_trans (inputZ_close _ _ _)
  unfold g u
  rw [full_gate,add_sub_cancel_left]
  exact axis_cap he S (fun j => ip (x j) (x i)) (fun j => ip_cap j i)

theorem J_abs (he : 0 < η) (S : State) :
    |J η S| ≤ 2000000*η*(a S)^2*R S := by
  unfold J work
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hh : (∑ i : Site, weight eps i * (|a S| *(2000000*τ η S))) = 2000000*η*(a S)^2*R S := by
    rw [←sum_mul,total_weight (by decide : 0<L),τ]
    linear_combination 2000000*η*R S * sq_abs (a S)
  rw [←hh]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_mul,abs_of_pos (weight_pos input.2.2.1 input.2.2.2.1.le i),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (drive_bound _ _) (inputZ_move he S i) (abs_nonneg _) (abs_nonneg _))
    (weight_pos input.2.2.1 input.2.2.2.1.le i).le

theorem tangent_site {r b x y D : ℝ} (hd : |y-x| ≤ D) :
    drive r x * (y-x) ≤ gain (b*y) - gain (b*x) + (2*|b-r|+r^2*D)*D := by
  have h : |(drive b y-drive r x)*(y-x)| ≤ (2*|b-r|+r^2*D)*D := by
    rw [abs_mul]
    apply mul_le_mul ((drive_close b r y x).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hd (sq_nonneg _)))) hd (abs_nonneg _)
    have := (abs_nonneg _).trans hd
    positivity
  unfold drive at h ⊢
  linarith only [neg_le_abs ((b*decay (b*y) - r*decay (r*x))*(y-x)),
    h,gain_tangent (b*y) (b*x)]

theorem score_move (he : 0 < η) (S : State) (b : ℝ) :
    J η S ≤ score b (update L eps η S) - score b S +
      (2*|b-a S|+(a S)^2*(2000000*τ η S))*(2000000*τ η S) := by
  let B := (2*|b-a S|+(a S)^2*(2000000*τ η S))*(2000000*τ η S)
  have hh : B = ∑ i : Site, weight eps i * B := by
    rw [←sum_mul,total_weight (by decide : 0<L),one_mul]
  change J η S ≤ _ + B
  rw [hh,score,score,←sum_sub_distrib,←sum_add_distrib]
  unfold J work
  apply sum_le_sum
  intro i _
  rw [mul_assoc,←mul_sub,←mul_add]
  exact mul_le_mul_of_nonneg_left (tangent_site (inputZ_move he S i))
    (weight_pos input.2.2.1 input.2.2.2.1.le i).le

theorem envelope_move (he : 0 < η) (hk : 0 < k) (S : State) :
    J η S ≤ env hk (update L eps η S) - env hk S + k/2*(η*G S)^2 +
      (2*|anchor hk S-a S|+(a S)^2*(2000000*τ η S))*(2000000*τ η S) := by
  have hh := (anchor_ok hk (update L eps η S)).maximal hk (anchor hk S)
  change envAt _ _ _ ≤ env hk (update L eps η S) at hh
  have ha := mul_nonneg (mul_nonneg hk.le he.le) ((anchor_ok hk S).near hk).1
  have eb : env hk S = envAt k (anchor hk S) S := rfl
  unfold envAt at hh eb
  rw [G_step] at hh
  linarith only [score_move he S (anchor hk S),hh,ha,eb]

end MAIS.CoinLine.Parity
