module

public import RankCompetition.NR01.TransferEigenspaces
public import RankCompetition.NR01.TransferMidAngles

/-! A factorization gives two sets of outputs of one reflection.
One set has height zero and the other has a common negative height. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical InnerProductSpace

namespace RankCompetition.NR01.Transfer.Feedback
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ} {R : Mirror r}

def Vertices (R : Mirror r) (n : ℕ) :=
  ∀ i : Fin n, Out R 2 0 (2*cos (ray i)) (2*sin (ray i))

def Sides (R : Mirror r) (n : ℕ) :=
  ∀ i : Fin n, Out R (cos (theta n)^2+1) (cos (theta n)^2-1)
    (2*(cos (theta n)*cos (axis i))) (2*(cos (theta n)*sin (axis i)))

def Realizes (R : Mirror r) (n : ℕ) := Vertices R n ∧ Sides R n

def Fixed (R : Mirror r) (U : Fin n → Fin r → ℝ) :=
  ∀ i, R.map (pack (U i) (cos (theta n)) (cos (axis i)) (sin (axis i))) =
    pack (U i) (cos (theta n)) (cos (axis i)) (sin (axis i))

def Negated (R : Mirror r) (V : Fin n → Fin r → ℝ) :=
  ∀ i, R.map (pack (-V i) 1 (-cos (ray i)) (-sin (ray i))) =
    -pack (-V i) 1 (-cos (ray i)) (-sin (ray i))

variable {U V : Fin n → Fin r → ℝ}

lemma axes (hf : ∀ i j, slack n i j = ∑ k, U i k * V j k) :
    ∃ R : Mirror r, Fixed R U ∧ Negated R V := by
  apply common_reflection
    (fun i => pack (U i) (cos (theta n)) (cos (axis i)) (sin (axis i)))
    (fun j => pack (-V j) 1 (-cos (ray j)) (-sin (ray j)))
  intro i j
  rw [pack_inner]
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib,← hf,scalar]
  ring

lemma Fixed.midpoint (h : Fixed R U) (hn : 3 ≤ n) (i : Fin n) :
    let F := (2*cos (theta n))⁻¹ • (U (before i) + U i)
    R.map (pack F 1 (cos (ray i)) (sin (ray i))) = pack F 1 (cos (ray i)) (sin (ray i)) := by
  have hh : ∀ j, R.map (pack (U j) (cos (theta n)) (cos (axis j)) (sin (axis j))) =
      (1:ℝ) • pack (U j) (cos (theta n)) (cos (axis j)) (sin (axis j)) :=
    fun j => by rw [one_smul,h j]
  have he := eigen_add (hh (before i)) (hh i) (2*cos (theta n))⁻¹
  have hc := (mul_pos (by norm_num : (0:ℝ) < 2) (Gon.cos_pos hn)).ne'
  rw [one_smul,(axis_mid i).1,(axis_mid i).2,← two_mul,
    inv_mul_cancel₀ hc,inv_mul_cancel_left₀ hc,inv_mul_cancel_left₀ hc] at he
  exact he

lemma Negated.midpoint (h : Negated R V) (i : Fin n) :
    let G := (2:ℝ)⁻¹ • (V i + V (after i))
    let a := cos (theta n) * cos (axis i)
    let b := cos (theta n) * sin (axis i)
    R.map (pack (-G) 1 (-a) (-b)) = -pack (-G) 1 (-a) (-b) := by
  have hh : ∀ j, R.map (pack (-V j) 1 (-cos (ray j)) (-sin (ray j))) =
      (-1:ℝ) • pack (-V j) 1 (-cos (ray j)) (-sin (ray j)) :=
    fun j => by rw [neg_one_smul,h j]
  have he := eigen_add (hh i) (hh (after i)) (2:ℝ)⁻¹
  rw [neg_one_smul,← neg_add,← neg_add,← neg_add,(root_mid i).1,(root_mid i).2,smul_neg] at he
  rw [show (2:ℝ)⁻¹*(1+1) = 1 by norm_num,
    show (2:ℝ)⁻¹ * -(2*cos (theta n)*cos (axis i)) = -(cos (theta n)*cos (axis i)) by ring,
    show (2:ℝ)⁻¹ * -(2*cos (theta n)*sin (axis i)) = -(cos (theta n)*sin (axis i)) by ring] at he
  exact he

lemma vertices (hn : 3 ≤ n) (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ i k, 0 ≤ V i k)
    (hf : Fixed R U) (hg : Negated R V) : Vertices R n := by
  intro i
  let F := (2*cos (theta n))⁻¹ • (U (before i)+U i)
  have hp (k) : 0 ≤ F k := mul_nonneg
    (inv_nonneg.mpr (mul_nonneg zero_le_two (Gon.cos_pos hn).le)) (add_nonneg (hu _ _) (hu _ _))
  have hq : (1:ℝ) * 1 = cos (ray i)^2 + sin (ray i)^2 := by rw [cos_sq_add_sin_sq,one_mul]
  simpa [one_add_one_eq_two] using eigen_response hp (hv i) (hf.midpoint hn i) (hg i) hq

lemma sides (hn : 3 ≤ n) (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ i k, 0 ≤ V i k)
    (hf : Fixed R U) (hg : Negated R V) : Sides R n := by
  intro i
  let G := (2:ℝ)⁻¹ • (V i + V (after i))
  have hp (k) : 0 ≤ G k :=
    mul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) (add_nonneg (hv _ _) (hv _ _))
  have hh := congrArg (fun w => cos (theta n) • w) (hf i)
  rw [← map_smul,pack_scale,← sq] at hh
  have hq : cos (theta n)^2 * 1 =
      (cos (theta n)*cos (axis i))^2 + (cos (theta n)*sin (axis i))^2 := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq]
  exact eigen_response (fun k => mul_nonneg (Gon.cos_pos hn).le (hu i k)) hp hh (hg.midpoint i) hq

theorem of_factors (hn : 3 ≤ n) (h : Factors (slack n) r) :
    ∃ R : Mirror r, Realizes R n := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  obtain ⟨R,hf,hg⟩ := axes (U := u) (V := fun j k => v k j) he
  exact ⟨R,vertices hn hu (fun _ _ => hv _ _) hf hg,sides hn hu (fun _ _ => hv _ _) hf hg⟩

end RankCompetition.NR01.Transfer.Feedback
