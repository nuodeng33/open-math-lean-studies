module

public import StructureCompetition.IsolatedGaps.Readouts

/-! The two folds on the whole complement. The coordinate used for translation is never a pivot. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

inductive Side where
  | plus
  | minus
  deriving DecidableEq, Fintype

def Side.sign : Side → ℝ
  | .plus => 1
  | .minus => -1

def Side.code : Side → ℝ
  | .plus => 1
  | .minus => 2

def displacement (l : Level) (c : ℝ) := (l.budget:ℝ)-c
def unitRow (l : Level) (x : ℝ) : ℝ[X] := C x * X^(l.degree-5)
def normSq (l : Level) (b : ℝ[X]) := ∑ j ∈ Finset.range (l.degree-3), b.coeff j ^ 2
def radius (l : Level) (σ : Side) (c : ℝ) (b : ℝ[X]) :=
  normSq l (b-unitRow l (2*σ.sign*displacement l c))
def fold (l : Level) (σ : Side) (c : ℝ) (b : ℝ[X]) (s : ℝ) :=
  3 + σ.sign * (1 - radius l σ c b + s^2)
def threshold (σ : Side) (z : ℝ) := 1-σ.sign*(z-3)

variable (l : Level) (σ : Side) (c : ℝ) (b : ℝ[X])

lemma unitRow_coeff (x : ℝ) : (unitRow l x).coeff (l.degree-5) = x := by
  simp [unitRow,coeff_X_pow]

lemma unitRow_bare (x : ℝ) : Bare l (unitRow l x) := by
  have hh := cap_gap l
  refine ⟨(natDegree_C_mul_le ..).trans ?_,off_high (by omega) x⟩
  rw [natDegree_X_pow]
  omega

lemma normSq_zero : normSq l 0 = 0 := by simp [normSq]

lemma normSq_unit (x : ℝ) : normSq l (unitRow l x) = x^2 := by
  have hh := l.degree_pos
  rw [normSq,Finset.sum_eq_single (l.degree-5),unitRow_coeff]
  · intro i _ hi
    simp [unitRow,coeff_X_pow,hi]
  intro h
  exact False.elim (h (Finset.mem_range.mpr (by omega)))

lemma normSq_nonneg : 0 ≤ normSq l b :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma fifth_le (l : Level) (b : ℝ[X]) : b.coeff (l.degree-5) ^ 2 ≤ normSq l b := by
  have hh := l.degree_pos
  exact Finset.single_le_sum (f := fun j => b.coeff j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr (by omega))

lemma radius_nonneg : 0 ≤ radius l σ c b := normSq_nonneg _ _

lemma radius_ge : (b.coeff (l.degree-5)-2*σ.sign*displacement l c)^2 ≤ radius l σ c b := by
  unfold radius
  apply le_trans _ (fifth_le l _)
  rw [coeff_sub,unitRow_coeff]

lemma radius_zero : radius l σ c 0 = 4 * displacement l c ^ 2 := by
  rw [radius,zero_sub]
  have hn (p : ℝ[X]) : normSq l (-p) = normSq l p := by simp [normSq]
  rw [hn,normSq_unit]
  cases σ <;> simp only [Side.sign] <;> ring

theorem fold_iff (z s : ℝ) : fold l σ c b s = z ↔ s^2 = radius l σ c b - threshold σ z := by
  cases σ <;> simp only [fold,threshold,Side.sign] <;> constructor <;> intro h <;> linarith

theorem fold_exists (z : ℝ) :
    (∃ s, fold l σ c b s = z) ↔ threshold σ z ≤ radius l σ c b := by
  simp only [fold_iff]
  constructor
  · rintro ⟨s,he⟩
    exact sub_nonneg.mp (he ▸ sq_nonneg s)
  intro h
  exact ⟨_,Real.sq_sqrt (sub_nonneg.mpr h)⟩

theorem fold_choices (s t : ℝ) : fold l σ c b t = fold l σ c b s ↔ t = s ∨ t = -s := by
  rw [fold_iff,← (fold_iff l σ c b _ s).mp rfl,sq_eq_sq_iff_eq_or_eq_neg]

end

end StructureCompetition.IsolatedGaps
