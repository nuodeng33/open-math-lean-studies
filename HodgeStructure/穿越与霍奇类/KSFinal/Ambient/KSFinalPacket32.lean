import KSFinalDegree32

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Forms
open Polynomial
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

/-- The input mask is supplied before the polynomial. -/
def exactCost (p : Module.End K (Square K N)) (Ω : Fourth K N) (r : ℕ) : Prop :=
  let H := (adjoint C hc).mask
  let R := measure C hc Ω
  (∃ f : Polynomial K, aeval R f * H = p ∧ f.natDegree = r) ∧
    (∀ f : Polynomial K, aeval R f * H = p → r ≤ f.natDegree)

variable (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : Fintype.card N = 32)
include hf hn

theorem cost_thirty_two (hd : Fintype.card I = 8 ∨ Fintype.card I = 9) :
    exactCost C hc (F.proj (tr K N)) (packet F C) (allowed (Fintype.card I)).card := by
  have h1 : tr K N 1 = (32:ℕ) := by rw [← hn];exact Matrix.trace_one
  have hv : tr K N 1 ≠ 0 := by rw [h1];norm_num
  unfold exactCost
  rw [observe_packet F C hc hf hv]
  exact F.degree_thirty_two C hc (fun i => (adjoint_fixed C hc _).mpr (hf i)) hd hn

theorem cost_eight (hd : Fintype.card I = 8) :
    exactCost C hc (F.proj (tr K N)) (packet F C) 8 := by
  have h := cost_thirty_two F C hc hf hn (Or.inl hd)
  rw [hd,count_eight] at h
  exact h

theorem cost_nine (hd : Fintype.card I = 9) :
    exactCost C hc (F.proj (tr K N)) (packet F C) 4 := by
  have h := cost_thirty_two F C hc hf hn (Or.inr hd)
  rw [hd,count_nine] at h
  exact h

end Forms
end
end KSFinal
