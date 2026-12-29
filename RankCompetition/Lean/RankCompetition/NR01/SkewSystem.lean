module

public import RankCompetition.NR01.OddFactors

/-!
A coordinatewise absolute-value equation with two real outputs.
The real bilinear form keeps the orientation of the original slack matrix.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

abbrev Vec (r : ℕ) := Fin r → ℝ

def form (t : ℝ) (z w : ℂ) : ℝ :=
  (z.re - t*z.im)*w.re + (z.im + t*z.re)*w.im

lemma form_same (t : ℝ) (z : ℂ) :
    form t z z = z.re^2 + z.im^2 := by unfold form; ring

lemma form_right_add (t : ℝ) (z u v : ℂ) :
    form t z (u+v) = form t z u + form t z v := by
  simp only [form,Complex.add_re,Complex.add_im]; ring

lemma form_left_add (t : ℝ) (z u v : ℂ) :
    form t (u+v) z = form t u z + form t v z := by
  simp only [form,Complex.add_re,Complex.add_im]; ring

lemma form_right_smul (t : ℝ) (z w : ℂ) (s : ℝ) :
    form t z (s • w) = s * form t z w := by
  simp only [form,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]; ring

lemma form_left_smul (t : ℝ) (z w : ℂ) (s : ℝ) :
    form t (s • z) w = s * form t z w := by
  simp only [form,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]; ring

variable {n r : ℕ}

theorem slack_form (hn : 3 ≤ n) (i j : Fin n) :
    slack n i j = cos (theta n) * (1 - form (tan (theta n)) (root i) (root j)) := by
  have hc := (Odd.Gon.cos_pos hn).ne'
  have hs : slack n i j = cos (theta n) - cos (ray i + theta n - ray j) := by
    unfold slack entry ray
    push_cast
    congr 2
    ring
  rw [hs,cos_sub,cos_add,sin_add,form,root_re,root_re,root_im,root_im,tan_eq_sin_div_cos]
  field_simp

theorem form_unit (t : ℝ) (i : Fin n) : form t (root i) (root i) = 1 := by
  rw [form_same,root_re,root_im,add_comm,sin_sq_add_cos_sq]

/-- The two linear maps have a common constraint on the whole ambient space.
In particular the symmetric and alternating parts are both prescribed. -/
structure System (t : ℝ) (r : ℕ) where
  m : Vec r
  pos : ∀ k, 0 < m k
  unit : m ⬝ᵥ m = 1
  M : Vec r →ₗ[ℝ] Vec r
  L : Vec r →ₗ[ℝ] ℂ
  mass : ∀ b, m ⬝ᵥ (M b + b) = 0
  law : ∀ b d, (M b - b) ⬝ᵥ (M d + d) = - form t (L b) (L d)

variable {t : ℝ}

def System.Solves (D : System t r) (b : Vec r) : Prop :=
  D.m ⬝ᵥ b = 0 ∧ ∀ k, |b k| = D.m k + D.M b k

def System.Image (D : System t r) : Set ℂ :=
  D.L '' {b | D.Solves b}

def System.Fills (D : System t r) (n : ℕ) : Prop :=
  ∀ i : Fin n, root i ∈ D.Image

end RankCompetition.NR01.Skew
