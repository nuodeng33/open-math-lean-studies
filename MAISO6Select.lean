module

public import MAISO6Minor
public import MAISO6RowMoment

@[expose] public section

/-! Every exact fit supplies a nonsingular covered core; each fresh row
has a uniform conditional negative moment relative to the previous minor. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6Noncancelling MeasureTheory Metric
open scoped ENNReal
variable {p n : ℕ} {J : Type}

def inputs (w : Params J p) (j : J) : InputPair p := ((w j).1, (w j).2.1)
def features (w : Params J p) (j : J) := square (inputs w j)

theorem exact_covered [Fintype J] [NeZero p] {w : Params J p} (hw : output w = target) :
    Covers (features w) := by
  intro a
  by_contra h
  push_neg at h
  have hz : output w a.1 a.2 (a.1+a.2) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    exact mul_eq_zero_of_left (h j) _
  rw [hw] at hz
  simp [target] at hz

theorem covered_minor {A : J → Feature p} (hA : Covers A) :
    ∃ (n : ℕ) (r : Fin n → J) (c : Cols n p), n ≤ p^2 ∧ Function.Injective r ∧
      Function.Injective c ∧ minor (A ∘ r) c ≠ 0 ∧ Covers (A ∘ r) := by
  classical
  let P (k : ℕ) := ∃ (r : Fin k → J) (c : Cols k p), minor (A ∘ r) c ≠ 0
  let k := Nat.findGreatest P (p^2)
  have he : P 0 := ⟨Fin.elim0,Fin.elim0,by simp [minor]⟩
  obtain ⟨r,c,h⟩ := Nat.findGreatest_spec (Nat.zero_le (p^2)) he
  have hi : Function.Injective r := fun _ _ hg => rows_inj h (congrArg A hg)
  refine ⟨k,r,c,Nat.findGreatest_le _,hi,cols_inj h,h,?_⟩
  intro a
  by_contra hn
  push_neg at hn
  obtain ⟨j,hj⟩ := hA a
  have heq : A ∘ Fin.cons j r = Fin.cons (A j) (A ∘ r) := by
    funext i
    cases i using Fin.cases <;> simp
  have hn' : minor (A ∘ Fin.cons j r) (Fin.cons a c) ≠ 0 := by
    rw [heq,minor_step_axis _ _ _ _ hn]
    exact mul_ne_zero hj h
  have hk : k + 1 ≤ p^2 := by
    simpa [k,Cell,pow_two] using Fintype.card_le_of_injective _ (cols_inj hn')
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hk ⟨_,_,hn'⟩

theorem minor_moment (μ : Measure (InputPair p)) [μ.IsAddHaarMeasure]
    {α δ : ℝ} (ha : 0 < α) (ha' : α < 1) (hd : 0 < δ)
    (r : Rows n p) (c : Cols n p) {a : Cell p} (h : a ∉ Set.range c)
    (hz : Separated δ r) (R : ℝ) (u : InputPair p) :
    (∫⁻ t in ball 0 R, invpow α (minor (Fin.cons (square (u+t)) r) (Fin.cons a c)) ∂μ) ≤
      rowCost μ α δ R * invpow α (minor r c) := by
  have hle := row_moment μ ha ha' hd hz (normal_perp r (Fin.cons a c)) R u
  simp_rw [Q_eq,normal_eq] at hle
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply invpow_mono ha.le
  rw [abs_of_nonneg (norm_nonneg _)]
  exact normal_large _ _ h

#print axioms exact_covered
#print axioms covered_minor
#print axioms minor_moment
end
end MAIS.O6
