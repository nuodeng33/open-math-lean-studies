import BandRows

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {α : Type} [Fintype α]

theorem avg_le {w f : ι → ℝ} {E : ℝ} (hw : Balanced w)
    (hf : ∀ i, 0 < w i → f i ≤ E) :
    ∑ i, w i * f i ≤ E := by
  calc
    _ ≤ ∑ i, w i * E := sum_le_sum fun i _ => by
        rcases (hw.nn i).eq_or_lt with e|g
        · simp [←e]
        · exact mul_le_mul_of_nonneg_left (hf _ g) g.le
    _ = E := by rw [← sum_mul, hw.total, one_mul]

theorem absAvg {w f : ι → ℝ} {E : ℝ} (hw : Balanced w)
    (hf : ∀ i, 0 < w i → |f i| ≤ E) :
    |∑ i, w i * f i| ≤ E := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hw' (i : ι) := abs_of_nonneg (hw.nn i)
  simp_rw [abs_mul, hw']
  exact avg_le (f:=fun i => |f i|) hw hf

theorem offDiag {w p : ι → ℝ} {v u : ι → κ → ℝ} {E : ℝ}
    (hw : Balanced w) (hp : Balanced p)
    (h : ∀ i j, 0 < w i → 0 < p j → |dot (v i) (u j)| ≤ E) :
    |dot (avg w v) (avg p u)| ≤ E := by
  rw [distribute]
  apply absAvg hw
  intro i hi
  rw [right_distribute]
  exact absAvg hp fun j hj => h i j hi hj

def centers (b : α → ι → ℝ) (v : α → ι → κ → ℝ) :=
  fun a => avg (weights (b a)) (v a)

def Sufficient (b : α → ι → ℝ) : Prop :=
  ∀ a, (∀ i, 0 ≤ b a i) ∧ ∃ i j, i ≠ j ∧ 0 < b a i ∧ 0 < b a j

def Accurate (b : α → ι → ℝ) (v : α → ι → κ → ℝ) (E : ℝ) : Prop :=
  (∀ a i j, 0 < b a i → 0 < b a j → i ≠ j → 1-E < dot (v a i) (v a j)) ∧
  (∀ a c, a ≠ c → ∀ i j, 0 < b a i → 0 < b c j → |dot (v a i) (v c j)| ≤ E)

theorem forceIndependent {b : α → ι → ℝ} {v : α → ι → κ → ℝ} {E : ℝ}
    (hs : Sufficient b) (hn : (Fintype.card α : ℝ) * E ≤ 1)
    (ha : Accurate b v E) : Indep (centers b v) := by
  apply dominant hn
  · exact fun a => signed_strict (hs a).1 (hs a).2 (ha.1 a)
  · intro a c hac
    exact offDiag (balance (hs a).1 (hs a).2) (balance (hs c).1 (hs c).2)
      (fun i j hi hj => ha.2 a c hac i j (active (hs a).1 i hi) (active (hs c).1 j hj))

end Band
