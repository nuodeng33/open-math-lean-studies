module

public import LogRank.OppositeSpan

/-! The overlap of an anchor with a span of opposite-sign columns
is controlled by its own credit alone. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {K L : Matrix X X ℝ} {s : X → ℝ} {x : X} {c : ℝ}

theorem credit.opposite (h : credit K x s c) (hs : ∀ i, s i ^ 2 = 1)
    (u : X → ℝ) (hu : ∀ i, s i = s x → u i = 0) :
    (1 + 4*c)*(u ⬝ᵥ K.col x)^2 ≤ u ⬝ᵥ K *ᵥ u := by
  have he : u ⬝ᵥ signal K x s = (-2*s x)*(u ⬝ᵥ K.col x) := by
    rw [dotProduct,dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases he : s i = s x
    · simp [hu i he]
    have hv : s i + s x = 0 :=
      (mul_eq_zero.mp (show (s i-s x)*(s i+s x) = 0 by
        linarith only [hs i,hs x])).resolve_left (sub_ne_zero.mpr he)
    rw [signal,Matrix.col_apply,eq_neg_of_add_eq_zero_left hv]
    ring
  have hp := form_pos h.2 u
  rw [centerGram,sub_mulVec,dotProduct_sub,sub_mulVec,dotProduct_sub,smul_mulVec,
    dotProduct_smul,smul_eq_mul,quad_rank_one,quad_rank_one,he,mul_pow,mul_pow,hs] at hp
  linarith only [hp]

theorem credit.separates (h : credit K x s c) (hs : ∀ i, s i ^ 2 = 1) :
    Separates K x s c :=
  ⟨h.1,by simpa only [sub_add_cancel] using h.slice_le.add (slice_psd K x s h.1),
    h.opposite hs⟩

theorem Bridge.overlap (h : Bridge p t z L) (hp : ∀ x, 0 ≤ p x)
    (hc : Separates (kernel t z) x s c)
    (v : X → ℝ) (hv : ∀ i, s i = s x → v i = 0) :
    (1+4*c)*((L *ᵥ v) ⬝ᵥ L.col x)^2 ≤ p x * ((L *ᵥ v) ⬝ᵥ (L *ᵥ v)) := by
  have hu := hc.2.2 (weight p v) (by intro i he; simp [weight,hv i he])
  have he : (L *ᵥ v) ⬝ᵥ L.col x = √(p x) * (weight p v ⬝ᵥ (kernel t z).col x) := by
    rw [← adj h.1]
    rw [show L *ᵥ L.col x = (L*L).col x from rfl,h.2,dotProduct,dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [squareAt,Matrix.of_apply,col_apply,weight]
    ring
  rw [he,mul_pow,sq_sqrt (hp x),← adj h.1,mulVec_mulVec,h.2,at_form p]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (hp x)

theorem Bridge.projected (h : Bridge p t z L) (hp : ∀ x, 0 ≤ p x)
    (hc : Separates (kernel t z) x s c)
    {P : Matrix X X ℝ} (hsym : Pᵀ = P) (hid : P*P = P)
    (v : X → ℝ) (hv : ∀ i, s i = s x → v i = 0)
    (he : P *ᵥ L.col x = L *ᵥ v) :
    (P *ᵥ L.col x) ⬝ᵥ (P *ᵥ L.col x) ≤ p x/(1+4*c) := by
  have h0 := h.overlap hp hc v hv
  rw [← he] at h0
  have hk : (P *ᵥ L.col x) ⬝ᵥ (P *ᵥ L.col x) = (P *ᵥ L.col x) ⬝ᵥ L.col x := by
    rw [dotProduct_mulVec,← mulVec_transpose,hsym,mulVec_mulVec,hid]
  rw [← hk] at h0
  have hx : 0 < 1+4*c := by linarith only [hc.1]
  rcases (nn (P *ᵥ L.col x)).eq_or_lt with hz|hz
  · rw [← hz]
    exact div_nonneg (hp x) hx.le
  apply (le_div_iff₀ hx).mpr
  apply le_of_mul_le_mul_right _ hz
  linarith only [h0]

def side (s : X → ℝ) (b : ℝ) (i : X) : ℝ := if s i = b then 1 else 0

variable [DecidableEq X]

theorem side_mass (hs : ∀ i, s i ^ 2 = 1) {b : ℝ} (hb : b^2 = 1) (L : Matrix X X ℝ) :
    mass (diagonal (side s b) * L - L * diagonal (side s b)) = errors L s := by
  rw [mass_sum,errors]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal]
  have h (x) : s x = b ∨ s x = -b := by
    have he : (s x-b)*(s x+b) = 0 := by linarith only [hs x,hb]
    exact (mul_eq_zero.mp he).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hn : b ≠ -b := by intro hh; nlinarith
  rcases h i with hi|hi <;> rcases h j with hj|hj <;>
    simp [side,hi,hj,hn,Ne.symm hn]

end LogRank.Angle
