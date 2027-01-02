import WcCap

noncomputable section
namespace WeightCircle

variable {κ : Type} [Fintype κ]
variable (p v : κ → ℝ)

theorem squareMean (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    4*mean p v^2 ≤ moment p v 2 := by
  have b := block p (fun i => p i*v i^2) (fun i => p i*v i) (by
    intro i j
    have x := mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg (v i-v j))
    linarith only [x])
  rw [ht,one_mul] at b
  simp only [mean,moment,pow_one]
  linarith only [b]

theorem isolated (X : Row) (t : Match (fun _ : Unit => X) p v) :
    4*mean p v^2 ≤ X.after.trace2-X.before.trace2 := by
  have h := chart2 (fun _ : Unit => X) p v t
  simp only [highJet,lowJet,Jet.batch2,Fintype.sum_unique] at h
  rw [h]
  exact squareMean p v t.mass t.total

theorem upper (X : Row) (t : Match (fun _ : Unit => X) p v) (f : X.flat)
    (q : ℝ) (h : X.total = 2*q) :
    mean p v ^ 2 ≤ q/2 + q^2/X.budget := by
  have d := (isolated p v X t).trans (X.limTrace f)
  rw [h] at d
  rw [div_eq_mul_inv _ X.budget] at d ⊢
  linarith only [d]

end WeightCircle
