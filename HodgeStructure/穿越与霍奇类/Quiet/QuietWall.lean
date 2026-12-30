import QuietDigits

namespace QuietSlope
open Finset JointSlope
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

def wallEnergy (p q A B C : ℝ) := -(q^2*A-2*p*q*B+p^2*C)
def discr (r a z : ℝ) := a-2*r*z

theorem decomposition (p q A B C f g : ℝ) :
    p*q * discr (p+q) (A+2*B+C) (f+g) - wallEnergy p q A B C =
      (p+q)*(q*discr p A f+p*discr q C g) := by
  unfold discr wallEnergy
  ring

theorem wallBound {p q A B C f g : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : 0 ≤ discr p A f) (hg : 0 ≤ discr q C g) :
    wallEnergy p q A B C ≤ p*q * discr (p+q) (A+2*B+C) (f+g) := by
  rw [←sub_nonneg,decomposition]
  positivity

theorem rankBound {p q A B C f g : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : 0 ≤ discr p A f) (hg : 0 ≤ discr q C g)
    (he : 0 ≤ discr (p+q) (A+2*B+C) (f+g)) :
    4 * wallEnergy p q A B C ≤ (p+q)^2 * discr (p+q) (A+2*B+C) (f+g) := by
  have h := wallBound (B:=B) hp hq hf hg
  linarith [mul_le_mul_of_nonneg_right (show 4*(p*q) ≤ (p+q)^2 by nlinarith [sq_nonneg (p-q)]) he]

theorem singleSample {M : ℤ} (hM : 0 < M) (d : ℕ → ℤ) (n : ℕ)
    (h0 : code M d n = 0) {p q A B C f g L : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : 0 ≤ discr p A f) (hg : 0 ≤ discr q C g)
    (he : 0 ≤ discr (p+q) (A+2*B+C) (f+g))
    (hd : ∀ i, i < n → (d i : ℝ)^2 ≤ L^2 * wallEnergy p q A B C)
    (hc : L^2 * ((p+q)^2 * discr (p+q) (A+2*B+C) (f+g)) < 4*(M:ℝ)^2) :
    ∀ i, i < n → d i = 0 := by
  apply safeCode M hM d n h0
  intro i hi
  have h := mul_le_mul_of_nonneg_left (rankBound hp hq hf hg he) (sq_nonneg L)
  have hlt : (d i:ℝ)^2 < (M:ℝ)^2 := by linarith [hd i hi]
  rw [←sq_abs] at hlt
  have ht := (sq_lt_sq₀ (abs_nonneg _) (by exact_mod_cast hM.le)).mp hlt
  exact_mod_cast ht

theorem normalized {M : ℤ} (hM : 0 < M) (d : ℕ → ℤ) (n : ℕ)
    (h0 : code M d n = 0) {p q A B C f g L K : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : 0 ≤ discr p A f) (hg : 0 ≤ discr q C g)
    (he : 0 ≤ discr (p+q) (A+2*B+C) (f+g))
    (hd : ∀ i, i < n → (d i : ℝ)^2 ≤ L^2 * wallEnergy p q A B C)
    (hn : discr (p+q) (A+2*B+C) (f+g) ≤ K*(p+q)^2)
    (hc : L^2 * K * (p+q)^4 < 4*(M:ℝ)^2) :
    ∀ i, i < n → d i = 0 := by
  apply singleSample hM d n h0 hp hq hf hg he hd
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn (sq_nonneg (p+q))) (sq_nonneg L)
  exact lt_of_le_of_lt h (by convert hc using 1; ring)

end
end QuietSlope
