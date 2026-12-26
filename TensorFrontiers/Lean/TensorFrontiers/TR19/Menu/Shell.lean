module

public import TensorFrontiers.TR19.Grid.Approximation
public import TensorFrontiers.TR19.Odd.Pencil
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Round

/-!
# A sphere net on the boundary of an integer cube

Scale a unit vector so its largest coordinate in absolute value is `m`.
Rounding to nearest integers is exact there and loses at most one half
in each of the remaining coordinates. The normalized vector incurs
squared Euclidean error at most `(p - 1) / m²` in dimension `p`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Menu

open Pencil

namespace Shell

def box (p m : ℕ) : Finset (Fin p → ℤ) :=
  Finset.Icc (fun _ => -(m : ℤ)) (fun _ => (m : ℤ))

/-- The integer points on the boundary of a centered cube of radius `m`. -/
def points (p m : ℕ) := box p m \ box p (m - 1)

variable {p m : ℕ}

private theorem mem_box (z : Fin p → ℤ) : z ∈ box p m ↔ ∀ j, |z j| ≤ m := by
  rw [box, Finset.mem_Icc]
  exact ⟨fun h j => abs_le.mpr ⟨h.1 j,h.2 j⟩,
    fun h => ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩⟩

theorem bounds {z : Fin p → ℤ} (hz : z ∈ points p m) : z ≠ 0 ∧ ∀ j, |z j| ≤ m := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hz
  exact ⟨fun he => hb ((mem_box z).mpr (by simp [he])), (mem_box z).mp ha⟩

private theorem box_card (p m : ℕ) : (box p m).card = (2 * m + 1) ^ p := by
  have hi : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
    rw [Int.card_Icc]
    omega
  rw [box, Pi.card_Icc]
  simp [hi]

theorem card (p : ℕ) (hm : 1 ≤ m) :
    (points p m).card = (2 * m + 1) ^ p - (2 * m - 1) ^ p := by
  have hs : box p (m - 1) ⊆ box p m := by
    intro z hz
    apply (mem_box _).mpr
    exact fun j => ((mem_box _).mp hz j).trans (by omega)
  rw [points, Finset.card_sdiff_of_subset hs, box_card, box_card,
    show 2 * (m - 1) + 1 = 2 * m - 1 by omega]

private theorem neg_round (m : ℕ) : round (-(m : ℝ)) = -(m : ℤ) := by
  rw [← Int.cast_natCast, ← Int.cast_neg, round_intCast]

private theorem round_le_box {a : ℝ} (h : |a| ≤ m) : |round a| ≤ (m : ℤ) := by
  have hmono : Monotone (round : ℝ → ℤ) := by
    intro u v huv
    rw [round_eq, round_eq]
    exact Int.floor_mono (by linarith)
  have ha := hmono (abs_le.mp h).1
  have hb := hmono (abs_le.mp h).2
  rw [neg_round] at ha
  rw [round_natCast] at hb
  exact abs_le.mpr ⟨ha,hb⟩

private theorem round_exact (u : Fin p → ℝ) (i : Fin p) (hi : |u i| = (m : ℝ)) :
    (round (u i) : ℝ) = u i ∧ |round (u i)| = (m : ℤ) := by
  rcases (abs_eq (Nat.cast_nonneg m)).mp hi with he|he
  · rw [he, round_natCast]
    simp
  · rw [he, neg_round]
    simp

private theorem scale_norm (x : Fin p → ℝ) (hx : vecSq x = 1)
    (t : ℝ) (ht : 0 < t) (z : Fin p → ℤ) (hz : z ≠ 0) :
    t ^ 2 * vecSq (x - Grid.direction z) ≤
      4 * ∑ j, (t * x j - (z j : ℝ)) ^ 2 := by
  let X : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  let U : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Grid.direction z)
  let Z : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun i => (z i : ℝ))
  have hlen (v : Fin p → ℝ) (hv : vecSq v = 1) :
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))‖ = 1 := by
    unfold vecSq at hv
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, hv]
  have hx' : ‖X‖ = 1 := hlen x hx
  have hu : ‖U‖ = 1 := hlen _ (Grid.direction_unit z hz)
  have hZ : ‖Z‖ = Grid.length z := by
    simp [Z, Grid.length, EuclideanSpace.norm_eq, Real.norm_eq_abs]
  have he : Grid.length z • U = Z := by
    ext j
    change Grid.length z * ((z j : ℝ) / Grid.length z) = (z j : ℝ)
    exact mul_div_cancel₀ _ (Grid.length_pos z hz).ne'
  have hh : ‖Z - t • U‖ ≤ ‖t • X - Z‖ := by
    calc
      ‖Z - t • U‖ = |Grid.length z - t| := by
        rw [← he, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
      _ = |‖t • X‖ - ‖Z‖| := by
        rw [hZ, norm_smul, hx', mul_one, Real.norm_eq_abs, abs_of_pos ht, abs_sub_comm]
      _ ≤ ‖t • X - Z‖ := abs_norm_sub_norm_le _ _
  have hmain : ‖t • (X - U)‖ ≤ 2 * ‖t • X - Z‖ := by
    rw [smul_sub, two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ Z _).trans (add_le_add le_rfl hh)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hmain
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq] at hsq
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  simpa [X,U,Z,vecSq,Real.norm_eq_abs] using hsq

/-- One shell point gives the claimed normalized approximation. -/
theorem near (hm : 1 ≤ m) (x : Fin p → ℝ) (hx : vecSq x = 1) :
    ∃ z ∈ points p m, vecSq (x - Grid.direction z) ≤ ((p - 1 : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
  have hne : x ≠ 0 := by
    rintro rfl
    simp [vecSq] at hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (fun l => |x l|)
    ⟨j,Finset.mem_univ _⟩
  have hr : 0 < |x i| := (abs_pos.mpr hj).trans_le (hmax j (Finset.mem_univ _))
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  let t := (m : ℝ) / |x i|
  have ht : 0 < t := div_pos hm' hr
  have ht' : (m : ℝ) ≤ t := (le_div_iff₀ hr).mpr
    (mul_le_of_le_one_right hm'.le (Grid.abs_le_unit hx i))
  let u := fun j => t * x j
  let z := fun j => round (u j)
  have hu : |u i| = (m : ℝ) := by
    unfold u
    rw [abs_mul, abs_of_pos ht]
    exact div_mul_cancel₀ _ hr.ne'
  have hz (j : Fin p) : |z j| ≤ (m : ℤ) := by
    apply round_le_box
    rw [← hu]
    simp only [u, abs_mul]
    exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ _)) (abs_nonneg _)
  obtain ⟨hi1,hi2⟩ := round_exact u i hu
  have hmem : z ∈ points p m := by
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_box _).mpr hz, ?_⟩
    intro hh
    have hh' : |round (u i)| ≤ ((m - 1 : ℕ) : ℤ) := (mem_box _).mp hh i
    omega
  have hdist : ∑ l, (t * x l - (z l : ℝ)) ^ 2 ≤ ((p - 1 : ℕ) : ℝ) * (1 / 2) ^ 2 := by
    let f (l : Fin p) := (u l - (z l : ℝ)) ^ 2
    have hzero : f i = 0 := by simp [f,z,hi1]
    change ∑ l, f l ≤ _
    rw [← Finset.add_sum_erase _ _ hi, hzero, zero_add]
    have he (l : Fin p) : f l ≤ ((1 : ℝ) / 2) ^ 2 :=
      sq_le_sq.mpr ((abs_sub_round (u l)).trans (le_abs_self _))
    apply le_trans (Finset.sum_le_sum fun l _ => he l)
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  refine ⟨z,hmem,?_⟩
  have he := scale_norm x hx t ht z (bounds hmem).1
  have hsq := (sq_le_sq₀ hm'.le ht.le).mpr ht'
  have hnonneg : 0 ≤ vecSq (x - Grid.direction z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2), mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hsq hnonneg)
  linarith only [he,hdist]

variable {d : ℕ} (n : Fin d → ℕ)

/-- Integer tuples with a boundary point in every mode. -/
def tuples (m : ℕ) : Finset (Grid.IntInputs n) :=
  Fintype.piFinset (fun i => points (n i) m)

theorem card_tuples (hm : 1 ≤ m) :
    (tuples n m).card = ∏ i, ((2 * m + 1) ^ n i - (2 * m - 1) ^ n i) := by
  rw [tuples, Fintype.card_piFinset]
  simp only [card _ hm]

theorem mem_inputs {z : Grid.IntInputs n} (hz : z ∈ tuples n m) : z ∈ Grid.inputs n m := by
  have h (i) := bounds (Fintype.mem_piFinset.mp hz i)
  exact (Grid.mem_inputs n m z).mpr ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem near_inputs (hm : 1 ≤ m) {x : Inputs n} (hx : unitInputs n x) :
    ∃ z ∈ tuples n m, ∀ i, vecSq (x i - Grid.directions n z i) ≤
      ((n i - 1 : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
  choose z hz he using fun i => near hm (x i) (hx i)
  exact ⟨z,Fintype.mem_piFinset.mpr hz,he⟩

end Shell

end TensorFrontiers.TR19.Menu
