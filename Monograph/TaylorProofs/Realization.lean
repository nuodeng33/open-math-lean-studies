module

public import TaylorProofs.Quantitative
public import Histories.Wires

/-! The solution is unique inside the supplied box, and has precisely the manuscript operand degrees. -/
@[expose] public section
namespace MultiplicationBudget.Taylor32.Paper
open Polynomial Filter Topology MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
open scoped Matrix
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

open SharpCube Histories
noncomputable section

theorem sharp_unique {D : Data} (H : Valid D) (y : V 33)
    (hy : ∀ i, |base D i - y i| ≤ scaled D.eta) :
    ∃! x : V 33, x ∈ domain D.d ∧ F D x = y := by
  have hd : {x : V 33 | ‖x‖ ≤ scaled D.d.radius} = domain D.d := by
    ext x
    change ‖x‖ ≤ scaled D.d.radius ↔ ∀ i, |x i| ≤ scaled D.d.radius
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := x) (scaled_nonneg H.rad))
  have room := H.step.trans (mul_le_mul_of_nonneg_right H.room.le (by norm_num [scale]))
  have hf (i) : Covers {x : V 33 | ‖x‖ ≤ scaled D.d.radius}
      (⟨(chart (inputJet D.d) i).val,D.ji i⟩ : Jet 33) (fun x => F D x i) := by
    rw [hd]
    exact secants H i
  obtain ⟨x,hx,he⟩ := roots_of_raw (F D) (base D) (fun i => (chart (inputJet D.d) i).val)
    (c D) (ri D) D.ji (R D) D.d.radius D.eta D.error D.op D.lip
    H.rad H.eta H.err H.op H.lip H.lip_lt room (matrix_mem D) hf (residual_mem H)
    (fun i => (H.rows i).1) (fun i => (H.rows i).2.1) (fun i => (H.rows i).2.2) y hy
  have hx' : x ∈ domain D.d := by rw [← hd]; exact hx
  refine ⟨x,⟨hx',he⟩,fun z hz => ?_⟩
  have hh := contraction H y z x hz.1 hx'
  simp only [update,hz.2,he,sub_self,map_zero,sub_zero] at hh
  have ht : scaled D.lip < 1 := by
    rw [scaled,div_lt_one I.scale_pos]
    exact_mod_cast H.lip_lt
  by_contra hne
  exact (not_lt_of_ge hh) (mul_lt_of_lt_one_left (dist_pos.mpr hne) ht)

theorem unique_offset (y : V 33) (hy : ∀ i, |base data i - y i| ≤ scaled eta) :
    ∃! x : V 33, x ∈ domain box ∧ F data x = y := sharp_unique certificate y hy

def circuit (x : V 33) := Rank32.wire .product20 (fun i => C (par box x i)) X

lemma chart_iff (z : Fin 35 → ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ 32) :
    Rank32.wire .product20 (fun i => C (z i)) X = p ↔ chart z = fun i => p.coeff i.val := by
  constructor
  · intro he
    funext i
    rw [← he]
    exact chart_actual z i
  · intro hw
    ext i
    by_cases lt : i < 33
    · exact (chart_actual z ⟨i,lt⟩).symm.trans (congrFun hw ⟨i,lt⟩)
    · have hh := Rank32.wire_degree .product20 z
      rw [coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))]

lemma wire_iff (p : ℝ[X]) (hp : p.natDegree ≤ 32) (x : V 33) :
    circuit x = p ↔ F data x = fun i => p.coeff i.val := chart_iff (par box x) p hp

theorem unique_real_solution : ∃! x : V 33, x ∈ domain box ∧ circuit x = normalized := by
  simp_rw [wire_iff normalized normalized_degree]
  exact unique_offset _ normalized_near

theorem labelled_solution :
    Reaches (inputs ℝ) [(1,1),(2,2),(4,4),(4,8),(8,12),(12,20)] normalized := by
  obtain ⟨x,⟨_,he⟩,_⟩ := unique_real_solution
  rw [← he]
  exact wire_labelled .product20 (par box x)

theorem offset_small (x : V 33) (hx : x ∈ domain box) (he : circuit x = normalized) :
    ‖x‖ ≤ 10178 / (2:ℝ)^80 := by
  have h := (wire_iff _ normalized_degree x).mp he
  have ht (i : Fin 33) : |base data i - normalized.coeff i.val| ≤ (1:ℝ)/2^80 := by
    have e : scaled eta = (1:ℝ)/2^80 := by norm_num [scaled,eta,scale]
    rw [← e]
    exact normalized_near i
  have hm := movement (fun i => normalized.coeff i.val) x ht hx
  simpa only [update,h,sub_self,map_zero,sub_zero] using hm

end

end MultiplicationBudget.Taylor32.Paper
