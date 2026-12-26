module

public import RankCompetition.NR01.FluxField
public import RankCompetition.NR01.Model

/-! The normalized logarithmic derivatives of the upper half-plane kernel
have bounded second moments. These algebraic inequalities specify the
two disks used by the flux certificate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Flux

/-- A linear functional of the five unnormalized kernel moments. -/
def form (l m n H U V X Y : ℝ) : ℝ :=
  let A := 3/5*(X+H-V)
  let B := 3/5*(Y-U/3)
  let C := 2*H-V-A
  l^2*H + 2*l*m*U + 2*l*n*V + m^2*A + 2*m*n*B + n^2*C

def Moments (H U V X Y : ℝ) : Prop :=
  ∀ l m n, 0 ≤ form l m n H U V X Y

lemma moment_sub (l m n H U V X Y H' U' V' X' Y' : ℝ) :
    form l m n (H-H') (U-U') (V-V') (X-X') (Y-Y') =
    form l m n H U V X Y - form l m n H' U' V' X' Y' := by
  unfold form
  ring

lemma Moments.scale {H U V X Y k : ℝ} (h : Moments H U V X Y) (hk : 0 ≤ k) :
    Moments (k*H) (k*U) (k*V) (k*X) (k*Y) := by
  intro l m n
  convert mul_nonneg hk (h l m n) using 1
  unfold form
  ring

lemma Moments.sum {ι : Type*} {H U V X Y : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Moments (H i) (U i) (V i) (X i) (Y i)) :
    Moments (∑ i ∈ s, H i) (∑ i ∈ s, U i) (∑ i ∈ s, V i)
      (∑ i ∈ s, X i) (∑ i ∈ s, Y i) := by
  intro l m n
  convert Finset.sum_nonneg (s := s)
    (fun i hi => h i hi l m n) using 1
  unfold form
  simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma covariance {A B C : ℝ} (h : ∀ x y : ℝ, 0 ≤ A*x^2 + 2*B*x*y + C*y^2) :
    0 ≤ A+C ∧ B^2 ≤ A*C := by
  have ha : 0 ≤ A := by simpa using h 1 0
  have hc : 0 ≤ C := by simpa using h 0 1
  refine ⟨add_nonneg ha hc, ?_⟩
  rcases eq_or_lt_of_le ha with he | he
  · subst A
    have e := h (-(C+1)) B
    nlinarith [mul_nonneg hc (sq_nonneg B)]
  · have e := h (-B) A
    apply le_of_mul_le_mul_left _ he
    linarith only [e]

lemma moment_disks {u v a b : ℝ}
    (h : Moments 1 u v (a+u^2) (b+u*v)) :
    u^2 + v^2 + v ≤ 2 ∧
      (a-a0 u v)^2+(b-b0 u v)^2 ≤ radius u v ^ 2 := by
  let A := 3/5*(a+u^2+1-v)-u^2
  let B := 3/5*(b+u*v-u/3)-u*v
  let C := 2-v-3/5*(a+u^2+1-v)-v^2
  have hp : ∀ x y : ℝ, 0 ≤ A*x^2 + 2*B*x*y + C*y^2 := by
    intro x y
    convert h (-(x*u+y*v)) x y using 1
    unfold form A B C
    ring
  obtain ⟨h₁,h₂⟩ := covariance hp
  constructor
  · unfold A C at h₁
    linarith
  · have eq : radius u v ^ 2 - ((a-a0 u v)^2+(b-b0 u v)^2) =
        (25/9)*(A*C-B^2) := by
      unfold A B C a0 b0 radius
      ring
    linarith only [eq, h₂]

end RankCompetition.NR01.Transfer
