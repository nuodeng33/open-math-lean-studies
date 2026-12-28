import GaleBlock

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace GaleCharge


abbrev Vec := ℤ × ℤ

def line (v : Vec) : C × C →+ C where
  toFun x := v.1 • x.1 + v.2 • x.2
  map_zero' := by simp
  map_add' x y := by simp [smul_add]; abel

def det (v w : Vec) : ℤ := v.1*w.2 - v.2*w.1

theorem cont (v : Vec) : Continuous (line v) := by
  change Continuous (fun x : C × C => v.1 • x.1 + v.2 • x.2)
  fun_prop

theorem surj (v : Vec) (h : v ≠ 0) : Function.Surjective (line v) := by
  intro z
  by_cases hv : v.1 = 0
  · have hw : v.2 ≠ 0 := fun he => h (Prod.ext hv he)
    obtain ⟨y, hy⟩ := IsDivisibleBy.surjective_smul C ℤ hw z
    exact ⟨(0,y), by change v.1 • (0 : C) + v.2 • y = _; rw [smul_zero, zero_add]; exact hy⟩
  · obtain ⟨y, hy⟩ := IsDivisibleBy.surjective_smul C ℤ hv z
    exact ⟨(y,0), by change v.1 • y + v.2 • (0 : C) = _; rw [smul_zero, add_zero]; exact hy⟩

theorem one_measure {v : Vec} (hv : v ≠ 0) :
    MeasurePreserving (line v) μ volume :=
  AddMonoidHom.measurePreserving (cont v) (surj v hv) (by simp)

theorem pair_surj {v w : Vec} (hd : det v w ≠ 0) :
    Function.Surjective ((line v).prod (line w)) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := IsDivisibleBy.surjective_smul C ℤ hd x
  obtain ⟨b,hb⟩ := IsDivisibleBy.surjective_smul C ℤ hd y
  refine ⟨(w.2 • a - v.2 • b, v.1 • b - w.1 • a), ?_⟩
  change det v w • a = x at ha
  change det v w • b = y at hb
  rw [← ha, ← hb]
  apply Prod.ext
  · change v.1 • (w.2 • a - v.2 • b) + v.2 • (v.1 • b - w.1 • a) = det v w • a
    unfold det
    module
  · change w.1 • (w.2 • a - v.2 • b) + w.2 • (v.1 • b - w.1 • a) = det v w • b
    unfold det
    module

theorem pair_measure {v w : Vec} (hd : det v w ≠ 0) :
    MeasurePreserving ((line v).prod (line w)) μ μ :=
  AddMonoidHom.measurePreserving ((cont v).prodMk (cont w)) (pair_surj hd) rfl

theorem orthogonal (B D : Block) {v w : Vec} (hd : det v w ≠ 0) :
    (∫ x, B.wave (line v x) * D.wave (line w x) ∂μ) = 0 := by
  have hm : Measurable (fun t : C × C => B.wave t.1 * D.wave t.2) :=
    (B.meas.comp measurable_fst).mul (D.meas.comp measurable_snd)
  calc
    _ = ∫ t : C × C, B.wave t.1 * D.wave t.2 ∂μ := change (pair_measure hd) hm
    _ = _ := by rw [integral_prod_mul, B.mean, zero_mul]

theorem diagonal (B : Block) {v : Vec} (h : v ≠ 0) :
    (∫ x, B.wave (line v x) * B.wave (line v x) ∂μ) = B.power := by
  simp_rw [← sq]
  exact change (one_measure h) (B.meas.pow_const (2 : ℕ))

end GaleCharge
