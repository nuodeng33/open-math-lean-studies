import TiltPair

namespace TiltChoice
open Matrix Finset
noncomputable section

variable {I : Type*} [Fintype I] {Q : Matrix I I ℝ} {x y : I → ℝ}

variable {W : Type*} [Fintype W]
variable [DecidableEq I]

def signs (o : I) (i : I) : ℝ := if i=o then 1 else -1

def switch (o : I) (P : I → Matrix W W ℝ) (i : I) :=
  signs o i • P i

def positiveNear (o : I) (P T : I → Matrix W W ℝ) (b : ℝ) (x : I → ℝ) :=
  ∀ v : I → ℝ, ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d →
    b * (∑ i, signs o i * ((x + t • v) i)^2) ≤
       Matrix.trace (recombine (switch o P) (x + t • v) * recombine T (x + t • v))

variable {o : I} {P T : I → Matrix W W ℝ} {b : ℝ}

theorem near (ha : positiveNear o P T b x) :
    Around (shape (switch o P) T b (signs o)) x := by
  intro y
  obtain ⟨d,hd,h⟩ := ha y
  refine ⟨d,hd,fun t ht => ?_⟩
  rw [cost_trace]
  exact sub_nonneg.mpr (h t ht)

theorem at_mark (o : I) (P T : I → Matrix W W ℝ) (b : ℝ) :
    cost (shape (switch o P) T b (signs o)) (Pi.single o 1) =
      (P o * T o).trace - b := by
  rw [single_value,diag_entry]
  simp [switch,signs]

omit [Fintype I] in
theorem at_axis (P T : I → Matrix W W ℝ) (b : ℝ) {i : I} (hi : i ≠ o) :
    shape (switch o P) T b (signs o) i i =
      b - (P i * T i).trace := by
  rw [diag_entry]
  simp [switch,signs,hi,sub_eq_add_neg,add_comm]

theorem at_most (ha : positiveNear o P T b (Pi.single o 1)) (hb : (P o * T o).trace = b)
    {i : I} (hi : i ≠ o) : (P i * T i).trace ≤ b := by
  have hp := full_nonneg (near ha) ((at_mark _ _ _ _).trans (sub_eq_zero.mpr hb))
  have hu := diagonal_nonneg hp i
  rwa [at_axis P T b hi,sub_nonneg] at hu

theorem balanced (ha : positiveNear o P T b (Pi.single o 1)) (hb : (P o * T o).trace = b)
    (hd : (↑((univ : Finset I).erase o).card : ℝ) * b ≤
        ∑ i ∈ univ.erase o, (P i * T i).trace) :
    shape (switch o P) T b (signs o) = 0 := by
  let A := shape (switch o P) T b (signs o)
  have h0 : cost A (Pi.single o 1) = 0 := (at_mark _ _ _ _).trans (sub_eq_zero.mpr hb)
  apply by_trace (symmetric _ _ _ _) (near ha) h0
  change ∑ i, A i i ≤ 0
  rw [← Finset.add_sum_erase _ (fun i => A i i) (mem_univ o),
    ← single_value A,h0,zero_add]
  have h : ∑ i ∈ univ.erase o, A i i = ∑ i ∈ univ.erase o, (b - (P i * T i).trace) := by
    refine sum_congr rfl fun i hi => ?_
    exact at_axis P T b (mem_erase.mp hi).1
  rwa [h,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_nonpos]

theorem two_traces (ha : positiveNear o P T b (Pi.single o 1)) (hb : (P o * T o).trace = b)
    (hd : (↑((univ : Finset I).erase o).card : ℝ) * b ≤
        ∑ i ∈ univ.erase o, (P i * T i).trace) (z : I → ℝ) :
    Matrix.trace (recombine (switch o P) z * recombine T z) =
      b * (∑ i, signs o i * (z i)^2) := by
  apply sub_eq_zero.mp
  rw [← cost_trace,balanced ha hb hd]
  simp [cost]

end
end TiltChoice
