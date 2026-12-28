module

public import LogRank.SkewSylvester

/-! Convert columnwise tests on a commutator into a bound on the
Dirichlet form of the square-root coupling. No prior atom is divided out. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


theorem represent_bound {v : I → ℝ} {e : ℝ} (he : 0 ≤ e) (hc : C.PosSemidef)
    (h : ∀ u, (u ⬝ᵥ v)^2 ≤ e * (u ⬝ᵥ (C*C) *ᵥ u)) :
    ∃ w, C *ᵥ w = v ∧ w ⬝ᵥ w ≤ e := by
  have hn (u) (hu : (C*C) *ᵥ u = 0) : u ⬝ᵥ v = 0 := by
    have h0 := h u
    rw [hu,dotProduct_zero,mul_zero] at h0
    exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
  obtain ⟨u,hu⟩ := solve (psd_square (sym hc)) hn
  refine ⟨C *ᵥ u,by rw [mulVec_mulVec,hu],?_⟩
  have h0 := h u
  rw [← hu,← mulVec_mulVec,adj hc] at h0
  nlinarith only [he,h0]

def dirichlet (L : Matrix X X ℝ) (f : X → ℝ) :=
  ∑ i, ∑ j, (L i j)^2 * (f i - f j)^2

theorem right_meter {e : X → ℝ} {f : X → ℝ} {L : Matrix X X ℝ}
    (hl : L.PosSemidef) (he : ∀ x, 0 ≤ e x)
    (hh : ∀ x u, (u ⬝ᵥ (fun i => (L*L) i x * (f i - f x)))^2 ≤ e x * (u ⬝ᵥ (L*L) *ᵥ u)) :
    4 * dirichlet L f ≤ ∑ x, e x := by
  classical
  choose v hv hb using fun x => represent_bound (he x) hl (hh x)
  let E := (Matrix.of v)ᵀ
  have heq : diagonal f * (L*L) - L*L*diagonal f = L*E := by
    ext i j
    rw [Matrix.sub_apply,diagonal_mul,mul_diagonal]
    change _ = (L *ᵥ (v j)) i
    rw [hv]
    ring
  have ht : mass (diagonal f * L - L * diagonal f) = dirichlet L f := by
    rw [mass_sum,dirichlet]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Matrix.sub_apply,diagonal_mul,mul_diagonal]
    ring
  have h0 := skew_root hl (diagonal_transpose _) heq
  unfold E at h0
  rw [ht,mass_trans,mass_sum] at h0
  refine h0.trans (sum_le_sum fun i _ => ?_)
  simpa only [Matrix.of_apply,sq,dotProduct] using hb i

def weight (p u : X → ℝ) := fun i => √(p i)*u i

theorem at_form (p : X → ℝ) (A : Matrix X X ℝ) (u : X → ℝ) :
    u ⬝ᵥ squareAt p A *ᵥ u = weight p u ⬝ᵥ A *ᵥ weight p u := by
  simp only [dotProduct,mulVec,weight,squareAt,Matrix.of_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem shift_form (p : X → ℝ) (A : Matrix X X ℝ) (f u : X → ℝ) (x) :
    u ⬝ᵥ (fun i => squareAt p A i x * (f i - f x)) =
    √(p x) * (weight p u ⬝ᵥ (fun i => A i x * (f i - f x))) := by
  rw [dotProduct,dotProduct,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [weight,squareAt,Matrix.of_apply]
  ring

theorem Bridge.meter {e f : X → ℝ} {L : Matrix X X ℝ}
    (hb : Bridge p t z L) (hp : ∀ i, 0 ≤ p i) (he : ∀ x, 0 ≤ e x)
    (hh : ∀ x u, (u ⬝ᵥ target z x t (fun i => f i - f x))^2 ≤
      e x * (u ⬝ᵥ kernel t z *ᵥ u)) :
    4 * dirichlet L f ≤ ∑ x, p x * e x := by
  apply right_meter hb.1 (fun i => mul_nonneg (hp i) (he i))
  intro x u
  rw [hb.2,at_form,shift_form,mul_pow,Real.sq_sqrt (hp x),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh x (weight p u)) (hp x)

end LogRank.Angle
