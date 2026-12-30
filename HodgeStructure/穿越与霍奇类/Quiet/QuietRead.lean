import QuietOpens

namespace QuietSlope
open Finset JointSlope
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

open Filter Topology

theorem centerSample {M : ℤ} (hM : 0 < M) (n : ℕ) (d : ℕ → ℤ)
    (h : ∑ j ∈ range n, (d j : ℝ)*((M:ℝ)^j / (M:ℝ)^n) = 0) :
    code M d n = 0 := by
  have h0 : (M:ℝ)^n ≠ 0 := pow_ne_zero n (by exact_mod_cast hM.ne')
  simp only [←mul_div_assoc,←sum_div] at h
  have he := (div_eq_zero_iff.mp h).resolve_right h0
  unfold code
  exact_mod_cast he

def linearTest (d : ℕ → ℤ) {n : ℕ} (x : Fin n → ℝ) :=
  ∑ j : Fin n, (d j.val : ℝ) * x j

theorem sampleLinear {M : ℤ} (hM : 0 < M) (n : ℕ) (d : ℕ → ℤ)
    (h : linearTest d (fun j : Fin n => (M:ℝ)^j.val / (M:ℝ)^n) = 0) :
    code M d n = 0 := by
  apply centerSample hM n d
  rw [← Fin.sum_univ_eq_sum_range]
  exact h

theorem identically {n : ℕ} {d : ℕ → ℤ} (hd : ∀ i, i < n → d i = 0)
    (x : Fin n → ℝ) : linearTest d x = 0 := by
  apply sum_eq_zero
  intro i _
  rw [hd _ i.isLt,Int.cast_zero,zero_mul]

variable {T : Type*}

theorem chamber {n : ℕ} (f : T → ℕ → ℤ) (x : Fin n → ℝ)
    (h : ∀ i, linearTest (f i) x ≤ 0) (S : Finset T)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i, 0 < linearTest (f i) y → i ∈ S)
    {M : ℤ} (hM : 0 < M) (hx : x = fun j : Fin n => (M:ℝ)^j.val / (M:ℝ)^n)
    (hd : ∀ i, linearTest (f i) x = 0 → ∀ j, j<n → |f i j| < M) :
    ∀ᶠ y in 𝓝 x, ∀ i, linearTest (f i) y ≤ 0 := by
  apply finiteNear (fun i => linearTest (f i)) h _ _ S hs
  · intro i
    exact Continuous.continuousAt (continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (continuous_apply _))
  · intro i hi
    have he := sampleLinear hM n (f i) (hx ▸ hi)
    exact identically (safeCode M hM _ n he (hd i hi))

end
end QuietSlope
