module

public import RA18.SparseSplitCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A closed obstruction condition. The auxiliary output y avoids any
division at zero weights. We allow all smaller sets to make deletion
compatible with the cardinality budget. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r n : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}

def Boundary (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Prop :=
  ∀ S : Finset ι, S.card ≤ r → ∃ x : Fin r → ℝ, ∃ y : ι → ℝ,
    sq (A *ᵥ x) = 1 ∧ sq y ≤ 1 ∧ ∀ i ∈ S, (A *ᵥ x) i = Real.sqrt (w i) * y i

def scaled (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) :=
  Matrix.of fun i k => Real.sqrt (w i) * A i k

omit [Fintype ι] in
theorem scaled_apply (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (x : Fin r → ℝ) (i : ι) :
    (scaled A w *ᵥ x) i = Real.sqrt (w i) * (A *ᵥ x) i := by
  simp only [scaled,mulVec,dotProduct,of_apply,mul_assoc,mul_sum]

omit [Fintype ι] in
theorem scaled_full (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    Function.Injective (scaled A w).mulVec := by
  intro x y h
  apply ha
  funext i
  have he := congrFun h i
  rw [scaled_apply,scaled_apply] at he
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne' he

theorem scaled_sq (A : Matrix ι (Fin r) ℝ) (hw : ∀ i, 0 < w i) (x : Fin r → ℝ) :
    sq (scaled A w *ᵥ x) = cost A w x := by
  refine sum_congr rfl fun i _ => ?_
  rw [scaled_apply,mul_pow,Real.sq_sqrt (hw i).le]

theorem boundary_iff (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    Boundary (scaled A w) w ↔ Obstructed A w := by
  classical
  constructor
  · intro hb S hs
    obtain ⟨x,y,hx,hy,he⟩ := hb S hs.le
    have hn : x ≠ 0 := by
      intro hz
      rw [hz,mulVec_zero,(sq_zero_iff _).mpr rfl] at hx
      exact zero_ne_one hx
    refine ⟨x,hn,sub_nonpos.mpr ?_⟩
    rw [← scaled_sq A hw,hx]
    have hu (i) (hi : i ∈ S) : (A *ᵥ x) i = y i :=
      mul_left_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne'
        ((scaled_apply A w x i).symm.trans (he i hi))
    rw [sum_congr rfl (fun i hi => congrArg (fun z : ℝ => z ^ 2) (hu i hi))]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans hy
  intro hb S hs
  have hcard : r ≤ Fintype.card ι := by
    have hi := LinearMap.finrank_le_finrank_of_injective (f := A.mulVecLin) ha
    simpa only [Module.finrank_pi,Fintype.card_fin] using hi
  obtain ⟨T,hst,ht⟩ := exists_superset_card_eq hs hcard
  obtain ⟨x,hx,hg⟩ := hb T ht
  have hp := cost_pos ha hw hx
  let a := (Real.sqrt (cost A w x))⁻¹
  have he : a^2 * cost A w x = 1 := by
    unfold a
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨a • x,fun i => if i ∈ T then a * (A *ᵥ x) i else 0,?_,?_,?_⟩
  · rw [scaled_sq A hw]
    have hu (i) : w i * ((A *ᵥ (a • x)) i)^2 = a^2 * (w i * ((A *ᵥ x) i)^2) := by
      rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
      ring
    unfold cost
    simp_rw [hu]
    rw [← mul_sum]
    exact he
  · unfold sq
    simp only [ite_pow,zero_pow (by decide : 2 ≠ 0),mul_pow,← sum_filter,
      filter_mem_eq_inter,univ_inter,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (sub_nonpos.mp hg) (sq_nonneg a)).trans he.le
  intro i hi
  simp only [scaled_apply,mulVec_smul,Pi.smul_apply,smul_eq_mul,hst hi,↓reduceIte]

theorem positive_boundary (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hb : Boundary A w) :
    ∃ B : Matrix ι (Fin r) ℝ, Function.Injective B.mulVec ∧ Obstructed B w := by
  let B := Matrix.of fun i k => (Real.sqrt (w i))⁻¹ * A i k
  have he : scaled B w = A := by
    ext i k
    simp only [scaled,B,of_apply,← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne',
      one_mul]
  have hi : Function.Injective B.mulVec := by
    intro x y hv
    apply ha
    rw [← he]
    funext i
    rw [scaled_apply,scaled_apply,hv]
  exact ⟨B,hi,(boundary_iff hi hw).mp (he.symm ▸ hb)⟩

theorem make_frame {A : Frame n r} {w : Fin n → ℝ}
    (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) (hb : Obstructed A w) :
    ∃ U : Frame n r, Uᵀ * U = 1 ∧ Boundary U w := by
  obtain ⟨U,hu,C,he,_⟩ := whiten _ (scaled_full ha hw)
  have hc := (boundary_iff ha hw).mpr hb
  rw [he] at hc
  refine ⟨U,hu,fun S hs => ?_⟩
  obtain ⟨x,y,hx,hy,hz⟩ := hc S hs
  refine ⟨C *ᵥ x,y,?_,hy,?_⟩
  · rwa [mulVec_mulVec]
  rwa [mulVec_mulVec]

end RA18.Weight
