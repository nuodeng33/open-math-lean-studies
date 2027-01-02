module

public import LogRank.IrisGapPacket

/-! A sum over the latest occupied time, estimated by positive increments of covariance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I : Type} [Fintype I] {d n : ℕ}
    {A B S : Matrix I I ℝ} {c b ε : ℝ}

theorem score_zero (p : Mica.Packet I) (d : ℕ) (ε : ℝ) :
    Mica.score d ε p 0 = ε := by
  rw [Mica.score,add_eq_left]
  refine sum_eq_zero fun j _ => ?_
  have he := energy_scale (0 : Matrix I I ℝ) 0 (p.form j)
  simp only [zero_smul,zero_pow (Nat.succ_ne_zero j),zero_mul] at he
  rw [he,zero_div]

structure Track (n : ℕ) (c : ℝ) (X S : ℕ → Matrix I I ℝ) (b : ℕ → ℝ) : Prop where
  first : X 0 = 0
  pos : ∀ i ≤ n, (X i).PosSemidef
  next : ∀ i < n, (X (i+1) - X i).PosSemidef
  test : ∀ i < n, (S i).PosSemidef
  cover : ∀ i < n, (c • S i - X (i+1)).PosSemidef
  gain : ∀ i < n, (b i • (c • S i) - (X (i+1)-X i)).PosSemidef
  cost : ∀ i < n, 0 ≤ b i

variable {X Y : ℕ → Matrix I I ℝ} {a : ℕ → ℝ}

theorem Track.bound (h : Track n c X Y a) (hc : 1 ≤ c) (p : Mica.Packet I)
    (d : ℕ) (ε : ℝ) :
    Mica.score d ε p (X n) ≤
      ε + ∑ i ∈ range n, (d*a i)*(c^d*Mica.score d 0 p (Y i)) := by
  have hs := sum_range_sub (fun i => Mica.score d ε p (X i)) n
  rw [h.first,score_zero] at hs
  rw [add_comm,← sub_le_iff_le_add,← hs]
  refine sum_le_sum fun i hi => ?_
  have hv := mem_range.mp hi
  have hy := h.test i hv
  apply (score_gap (h.pos i hv.le) (h.pos _ hv) (hy.smul (zero_le_one.trans hc))
    (h.cost i hv) (h.next i hv) (h.cover i hv) (h.gain i hv) p d ε).trans
  exact mul_le_mul_of_nonneg_left (score_scale hy hc p d)
    (mul_nonneg (Nat.cast_nonneg _) (h.cost i hv))

end LogRank.Iris
