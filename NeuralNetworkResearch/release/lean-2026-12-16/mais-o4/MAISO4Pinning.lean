import MAISO4Patch
import MAISO4Single
import MAISO4Benchmark

/-! # Uniform weighted coercivity in the localized patches -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K : ℝ} {W : W3} {b : X3} {i j k : Fin 3}

theorem restrain (h : Reference q K) {D Z J H : ℝ}
    (hd : 0 ≤ D) (hz : 0 ≤ Z) (hj : 0 ≤ J)
    (hs : K*J < 1/500) (ho : J ≤ (11/5)*Z+4*D) (he : H^2 ≤ J^2 + D) :
    q/1000*D + q^2/10*Z ≤ slope q * J + q/100*D + 3/5*q^2*Z - 2*q^2*K*H^2 := by
  have hq := h.hq
  have hk := h.hk
  have ht : q*K*H^2 ≤ q/500*J + D/256 := by
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hq.le hk),
      mul_le_mul_of_nonneg_right hs.le (mul_nonneg hq.le hj),mul_le_mul_of_nonneg_right h.ht hd]
  linarith only [mul_le_mul_of_nonneg_left ht hq.le, mul_le_mul_of_nonneg_right h.ds hj,
    mul_le_mul_of_nonneg_left ho (sq_nonneg q),mul_le_mul_of_nonneg_right h.hu (mul_nonneg hq.le hd),
    mul_nonneg hq.le hd,mul_nonneg (sq_nonneg q) hz]

theorem tiny_product {t x : ℝ} (ht : |t| < 1/4096) (hx : x ∈ Icc (0:ℝ) 1) :
    |t*x| < 1/4096 := by
  rw [abs_mul, abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans_lt ht

theorem near_row {a g t b : ℝ} (ha : |a-1| < 1/4096) (hg : |g+1| < 1/4096)
    (ht : |t| < 1/4096) (hb : |b| < 1/4096) : NearRow a g b t := by
  intro x hx
  obtain ⟨_,_⟩ := abs_lt.mp ha
  obtain ⟨_,_⟩ := abs_lt.mp hg
  obtain ⟨_,_⟩ := abs_lt.mp hb
  obtain ⟨_,_⟩ := abs_lt.mp (tiny_product ht hx)
  simp only [Shell,Set.mem_Icc,Prod.le_def]
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩ <;> linarith

def disp (W : W3) (i j k : Fin 3) :=
  (G W i k)^2+(G W j k)^2

def centerError (q : ℝ) (W : W3) (b : X3) (i j k : Fin 3) :=
   penalty (G W i i-A q) (off q (G W i k) (b i)-B q)+
   penalty (G W j j-A q) (off q (G W j k) (b j)-B q)+
   penalty (G W k k-1) (off q (G W i k+G W j k) (b k))

theorem center_pos (q : ℝ) (W : W3) (b : X3) (i j k : Fin 3) :
    0 ≤ centerError q W b i j k := by
  unfold centerError penalty
  positivity

theorem disp_pos (W : W3) (i j k : Fin 3) : 0 ≤ disp W i j k := by
  unfold disp
  positivity

set_option maxHeartbeats 600000 in
theorem pinning (h : Reference q K) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hp : Patch K W b i j k) :
    2*ref q + q/1000*centerError q W b i j k + q^2/10*disp W i j k ≤
      tiedRisk (1-q) W b := by
  obtain ⟨ha,hb,hg,ht,hs,hh⟩ := hp
  have hq := h.hq
  have h₁ := pair_strong h (near_row (ha i) hg ht (hb i))
  have h₂ := pair_strong h (near_row (ha j) hg hs (hb j))
  have h₃ := single_strong (g:=G W i k) (t:=G W j k) (b:=b k) h
    (show 1/2 ≤ G W k k by linarith only [(abs_lt.mp (ha k)).1])
    (fun y hy x hx => by linarith only [(abs_lt.mp (tiny_product ht hy)).1,
      (abs_lt.mp (tiny_product hs hx)).1,(abs_lt.mp (hb k)).1])
  have hd : (G W i i-A q)^2+(G W j j-A q)^2 ≤ centerError q W b i j k := by
    unfold centerError penalty
    linarith only [sq_nonneg (off q (G W i k) (b i)-B q),
      sq_nonneg (off q (G W j k) (b j)-B q),sq_nonneg (G W k k-1),
      sq_nonneg (off q (G W i k+G W j k) (b k))]
  have hp' : Patch K W b i j k := ⟨ha,hb,hg,ht,hs,hh⟩
  have hr := restrain h (center_pos q W b i j k) (disp_pos W i j k)
    (show 0 ≤ G W i i+G W j j+2*G W i j by linarith only [G_bound W i j]) hh
    (by unfold disp; linarith only [hp'.opening (A q),hd])
    (show (G W i j + A q)^2 ≤ _ by
      linarith only [opening_square (G W i i) (G W j j) (A q) (G W i j),hd])
  rw [triple_cost hq.le (by linarith [h.hu]) W b i j k ij ik jk]
  unfold centerError disp at hr ⊢
  linarith only [hr,h₁,h₂,h₃]

#print axioms pinning

end
end MAIS.O4.Endpoint
