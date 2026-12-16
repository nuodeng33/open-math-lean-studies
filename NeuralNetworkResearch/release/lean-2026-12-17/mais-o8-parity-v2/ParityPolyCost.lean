import ParityPolySystem

/-! One-block contraction, with loss paid by actual mass. -/
noncomputable section
namespace MAIS.CoinLine.Parity.PolySize
open MeasureTheory Set Filter Finset Metric Real
open scoped ENNReal Classical Topology

variable {ι : Type} [Fintype ι] {S : System ι} {H : Bounds S}

variable (P : Piece H)

def total := ∫ x in P.face, P.f x
def peak := sSup (insert 0 (P.f '' P.face))
def cost := peak P * width P.face
def loss (H : Bounds S) := H.B * (2*H.L) * (2*(Fintype.card ι:ℝ)/H.ρ) * exp (H.K*H.radius)

theorem attained : IsGreatest (insert 0 (P.f '' P.face)) (peak P) :=
  ((P.compact.image_of_continuousOn P.cont).insert (0:ℝ)).isGreatest_sSup (Set.insert_nonempty ..)

theorem peak_nn : 0 ≤ peak P := (attained P).2 (Set.mem_insert _ _)
theorem cost_nn : 0 ≤ cost P := mul_nonneg (peak_nn P) (width_nn _)
theorem peak_ge {x} (hx : x ∈ P.face) : P.f x ≤ peak P :=
  (attained P).2 (Set.mem_insert_of_mem _ (mem_image_of_mem _ hx))

theorem peak_le {M : ℝ} (hm : 0 ≤ M) (h : ∀ x ∈ P.face, P.f x ≤ M) : peak P ≤ M := by
  rcases (attained P).1 with h0|⟨x,hx,he⟩
  · exact (show peak P = 0 from h0).trans_le hm
  · exact he.symm.trans_le (h x hx)

theorem peak_step (i : ι) : peak (step P i) ≤ H.B * peak P := by
  apply peak_le _ (mul_nonneg H.Bnn (peak_nn P))
  rintro _ ⟨x,hx,rfl⟩
  change S.J i (S.F i x) * P.f (S.G i (S.F i x)) ≤ _
  rw [S.undo i hx.2]
  exact mul_le_mul (H.jac_hi i _ (mem_image_of_mem _ hx.2)) (peak_ge P hx.1)
    (P.nn _ hx.1) H.Bnn

theorem total_integrable : IntegrableOn P.f P.face volume :=
  P.cont.integrableOn_compact P.compact

theorem peak_volume :
    peak P * volume.real P.face ≤ exp (H.K*H.radius) * total P := by
  have hc : IntegrableOn (fun _ : Point => peak P) P.face volume :=
    integrableOn_const P.compact.measure_lt_top.ne
  have hi : IntegrableOn (fun x => exp (H.K*H.radius)*P.f x) P.face volume :=
    (total_integrable P).const_mul _
  have hb : ∀ x ∈ P.face, peak P ≤ exp (H.K*H.radius)*P.f x := by
    intro x hx
    apply peak_le _ (mul_nonneg (exp_pos _).le (P.nn _ hx))
    intro y hy
    exact (P.control _ hy _ hx).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (H.rad _ (P.inside hy) _ (P.inside hx)) H.Knn))
      (P.nn _ hx))
  have hx := setIntegral_mono_on hc hi P.compact.measurableSet hb
  rw [setIntegral_const,smul_eq_mul,mul_comm,integral_const_mul] at hx
  exact hx

theorem loss_nn (H : Bounds S) : 0 ≤ loss H := by
  have hB := H.Bnn
  have hL := H.Lnn
  have hρ := H.ρpos
  unfold loss
  positivity

theorem cost_step (i : ι) : cost (step P i) ≤
    (H.B * (2*H.L) * peak P) * width (P.face ∩ S.cell i) := by
  have h := width_image (P.compact.inter_right (S.closed i)) (P.convex.inter (S.polygon i))
    H.Lnn ((S.smooth i).mono inter_subset_right)
    (fun _ hx _ hy => H.lip i _ hx.2 _ hy.2)
  exact (mul_le_mul (peak_step P i) h (width_nn _) (mul_nonneg H.Bnn (peak_nn P))).trans_eq
    (by ring)

theorem cost_block : (∑ i, cost (step P i)) ≤ (1/2)*cost P + loss H * total P := by
  have h₁ := width_split P.compact P.convex S.closed H.ρpos H.Nnn H.count
  have h₂ := sum_le_sum (s:=Finset.univ) (fun i _ => cost_step P i)
  have hn := mul_nonneg H.Bnn (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) H.Lnn)
  have hc : 0 ≤ 2*(Fintype.card ι:ℝ)/H.ρ := div_nonneg (by positivity) H.ρpos.le
  rw [←mul_sum] at h₂
  refine (h₂.trans (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hn (peak_nn P)))).trans ?_
  rw [mul_add]
  apply add_le_add
  · exact le_trans (le_of_eq (show _ = H.B*(2*H.L)*H.N*cost P by unfold cost;ring))
      (mul_le_mul_of_nonneg_right H.small (cost_nn P))
  · have h₃ := mul_le_mul_of_nonneg_left (peak_volume P) (mul_nonneg hn hc)
    unfold loss
    convert h₃ using 1 <;> ring

end MAIS.CoinLine.Parity.PolySize
