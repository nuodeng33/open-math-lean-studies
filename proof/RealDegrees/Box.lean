module

public import RealDegrees.System

/-! From dyadic data to exact evaluation in the original, unrestricted polynomial model. -/
@[expose] public section

namespace MultiplicationBudget.RealDegrees
open MatrixCertificates.Dyadic Polynomial

structure Certificate (r : ℕ) where
  chart : Chart (r+1)
  fc : Fin (r+1) → I
  slope : RI (r+1)
  inverse : Fin (r+1) → Fin (r+1) → ℤ

namespace Certificate

variable {r : ℕ} (d : Certificate r)

def residual (i : Fin (r+1)) := d.fc i + -(if i.val = r then 1 else 0)
def ri (i j : Fin (r+1)) := I.point (d.inverse i j)

def target (i : Fin (r+1)) : ℝ := if i.val = r then 1 else 0

def Row (i : Fin (r+1)) : Prop :=
  values d.chart.code d.chart.cp i = d.fc i ∧
  (values d.chart.code d.chart.jets i).slope = d.slope i ∧
  rowBound (errI d.ri d.slope i) ≤ 2^78 ∧
  (dotI (d.ri i) d.residual).bound ≤ 2^20 ∧
  rowBound (d.ri i) ≤ 2^18*scale

theorem near (h : ∀ i, d.Row i) (y : V (r+1))
    (hy : ∀ i, |target i - y i| ≤ eta) :
    ∃ w, d.chart.system w = y := by
  let R : RM (r+1) := fun i j => (d.inverse i j:ℝ)/(scale:ℝ)
  let value := fun i : Fin (r+1) => (values d.chart.code d.chart.jets i).val
  have hh := roots_of_raw d.chart.system target value d.residual d.ri d.slope R
    rad 256 (2^20) (2^18*scale) (2^78)
    (by norm_num [rad]) (by norm_num) (by norm_num) (by norm_num [scale]) (by norm_num)
    (by norm_num [scale]) (by norm_num [scale,rad])
  have hr (i j) : (d.ri i j).Mem (R i j) := I.mem_point _
  have hf (i) : Covers {x : V (r+1) | ‖x‖ ≤ (rad:ℝ)/(scale:ℝ)}
      (⟨value i,d.slope i⟩ : Jet (r+1)) (fun x => d.chart.system x i) := by
    rw [← (h i).2.1]
    exact d.chart.system_cover i
  have hc (i) : (d.residual i).Mem (d.chart.system 0 i - target i) := by
    have ha := d.chart.system_center i
    rw [(h i).1] at ha
    by_cases he : i.val = r
    · simpa only [residual,target,he,ite_true,sub_eq_add_neg] using ha.add I.mem_one.neg
    · simpa only [residual,target,ite_eq_right he,sub_eq_add_neg] using ha.add I.mem_zero.neg
  obtain ⟨w,_,hw⟩ := hh hr hf hc (fun i => (h i).2.2.1)
    (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2) y hy
  exact ⟨w,hw⟩

theorem exact_all (h : ∀ i, d.Row i) (hs : size d.chart.code ≤ r+1)
    (hr : 0 < r) (p : ℝ[X]) (hp : p.natDegree = r) :
    Computes (inputs ℝ) d.chart.code.word.length p := by
  have he : 0 < eta := by norm_num [eta,scale]
  have nz : p ≠ 0 := by intro h; simp [h] at hp; omega
  apply exact_coverage_of_local_monomial he ?_ p hp nz
  intro q hq close
  let y : V (r+1) := fun i => q.coeff i.val
  have ht (i : Fin (r+1)) : target i = (X^r : ℝ[X]).coeff i.val := by
    simp only [target,coeff_X_pow]
  obtain ⟨w,hw⟩ := d.near h y (fun i => by
    rw [ht,abs_sub_comm]
    exact close _ (by have := i.isLt; omega))
  have hm := matches_poly hs (d.chart.weights w) q hq (fun i => congrFun hw i)
  exact hm ▸ computes d.chart.code (d.chart.weights w)

end Certificate

end MultiplicationBudget.RealDegrees
