module

public import LogRank.CreditProduct

/-! Reciprocal prices give direct agreement estimates on the
coupling, before any row or column is removed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {x : I} {f : I → ℝ} {c d : ℝ} {L : Matrix X X ℝ}

theorem credit.bound (h : credit A x f c) (hc : 0 < c) (u : I → ℝ) :
    (u ⬝ᵥ signal A x f)^2 ≤ c⁻¹ * (u ⬝ᵥ A *ᵥ u) := by
  have hh := form_pos h.2 u
  rw [centerGram,sub_mulVec,dotProduct_sub,sub_mulVec,dotProduct_sub,quad_rank_one,
    smul_mulVec,dotProduct_smul,smul_eq_mul,quad_rank_one] at hh
  rw [le_inv_mul_iff₀ hc]
  linarith only [hh,sq_nonneg (u ⬝ᵥ A.col x)]

omit [Fintype I] in
theorem credit.reduce (h : credit A x f c) (hd : 0 ≤ d)
    (hdc : d ≤ c) : credit A x f d := by
  have hh := h.2.add ((outer (signal A x f)).smul (sub_nonneg.mpr hdc))
  refine ⟨hd,?_⟩
  rw [sub_smul] at hh
  convert hh using 1
  abel

theorem Bridge.price_bound {s f : X → ℝ} (h : Bridge p t z L)
    (hp : ∀ x, 0 ≤ p x) (hs : ∀ x, 0 < s x)
    (hf : ∀ x, credit (kernel t z) x f (s x)) :
    4 * dirichlet L f ≤ ∑ x, p x * (s x)⁻¹ :=
  h.meter hp (fun x => (inv_pos.mpr (hs x)).le) (fun x => (hf x).bound (hs x))

def errors (L : Matrix X X ℝ) (f : X → ℝ) :=
  ∑ i, ∑ j, if f i = f j then (0:ℝ) else (L i j)^2

theorem sign_dirichlet {f : X → ℝ} (hf : ∀ i, f i ^ 2 = 1) (L : Matrix X X ℝ) :
    dirichlet L f = 4 * errors L f := by
  rw [dirichlet,errors,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  · simp [‹f i = f j›]
  have he : f i + f j = 0 := by
    have hh : (f i-f j)*(f i+f j) = 0 := by linarith only [hf i,hf j]
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ‹_›)
  have h₁ : (f i-f j)^2 = 4 := by nlinarith only [hf i,hf j,congrArg (· ^ 2) he]
  rw [h₁,mul_comm]

theorem repeated_pos (hc : 0 < c) {n : ℕ} (hn : 0 < n) : 0 < repeated n c := by
  refine div_pos (sub_pos.mpr (one_lt_pow₀ ?_ hn.ne')) (by norm_num)
  linarith only [hc]

theorem Bridge.sign_bound {n : ℕ} {s f : X → ℝ} (h : Bridge p (n*t) z L)
    (hp : ∀ x, 0 ≤ p x) (hs : ∀ x, 0 < s x) (hn : 0 < n) (hf : ∀ i, f i ^ 2 = 1)
    (h0 : ∀ x, credit (kernel t z) x f (s x)) :
    16 * errors L f ≤ ∑ x, p x * (repeated n (s x))⁻¹ := by
  have h' := h.price_bound hp (fun i => repeated_pos (hs i) hn)
    (fun x => (h0 x).times hf n)
  rw [sign_dirichlet hf] at h'
  linarith only [h']

end LogRank.Angle
