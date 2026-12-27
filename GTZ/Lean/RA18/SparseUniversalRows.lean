module

public import RA18.SparseUniversal
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In rank at least two every row can exceed the weighted covariance by itself on a suitable direction. A contact witness must use at least two selected coordinates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

variable {i : ι} {x : Fin r → ℝ}

private theorem direction (hr : 2 ≤ r) (x : Fin r → ℝ) :
    ∃ h : Fin r → ℝ, h ≠ 0 ∧ h ⬝ᵥ x = 0 := by
  let B : Matrix Unit (Fin r) ℝ := Matrix.of fun _ => x
  obtain ⟨h,hh,he⟩ := small_cut B (S := univ) (by simp;omega)
  exact ⟨h,hh,(dotProduct_comm h x).trans (he () (mem_univ _))⟩

theorem single_gain (hm : Minimum A w) (hr : 2 ≤ r) (i : ι) :
    ∃ x, cost A w x < ((A *ᵥ x) i)^2 := by
  classical
  by_contra! hn
  have he (T : Finset ι) (hT : Effective A w T i) :
      ∃ y, y ≠ 0 ∧ gap A w T y = 0 ∧ gap A w {i} y = 0 := by
    obtain ⟨y,hy,hz⟩ := small_cut A (S := T.erase i)
      (by rw [card_erase_of_mem hT.mem,hT.card];omega)
    have hh : (∑ j ∈ T, ((A *ᵥ y) j)^2) = ((A *ᵥ y) i)^2 :=
      sum_eq_single_of_mem i hT.mem (fun j hj hji =>
        sq_eq_zero_iff.mpr (hz j (mem_erase.mpr ⟨hji,hj⟩)))
    have hp := le_antisymm (hn y) ((sub_nonneg.mp (hT.psd y)).trans_eq hh)
    exact ⟨y,hy,by rw [gap,hh,hp,sub_self],by rw [gap,sum_singleton,hp,sub_self]⟩
  let h : Fin r → ℝ := fun _ => 1
  have hh : h ≠ 0 := fun h0 => one_ne_zero (α := ℝ) (congrFun h0 ⟨0,by omega⟩)
  obtain ⟨T,hT,_⟩ := contact_spans hm i hh
  obtain ⟨z,hz,hg,hz'⟩ := he T hT
  obtain ⟨u,hu,hu'⟩ := direction hr z
  obtain ⟨S,hS,hs⟩ := contact_spans hm i hu
  obtain ⟨y,hy,hy',hy''⟩ := he S hS
  let t := -(A *ᵥ y) i / (A *ᵥ z) i
  have hz₁ : gap A w {i} (y+t • z) = 0 := by
    have hp (x) : 0 ≤ -gap A w {i} x := by
      rw [gap,sum_singleton,neg_nonneg,sub_nonpos]
      exact hn x
    have hc (a b : ℝ) : gap A w {i} (a • y+b • z) =
        a*b*(gap A w {i} (y+z)) := by
      have he' : gap A w {i} (a • y+b • z) =
          a*b*gap A w {i} (y+z) + (a^2-a*b)*gap A w {i} y +
          (b^2-a*b)*gap A w {i} z := by
        simp only [Joint.gap_as_sum,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,
          smul_eq_mul,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [he',hy'',hz',mul_zero,mul_zero,add_zero,add_zero]
    have hneg := hp ((1:ℝ) • y + (-1:ℝ) • z)
    rw [hc] at hneg
    have hh' : gap A w {i} (y+z) = 0 := by linarith only [hneg,hp (y+z)]
    simpa only [one_smul,hh',mul_zero] using hc 1 t
  have hz₂ : (A *ᵥ (y+t • z)) i = 0 := by
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      show t * (A *ᵥ z) i = -(A *ᵥ y) i from div_mul_cancel₀ _ (hT.detects _ hz hg),
      add_neg_cancel]
  rw [gap,sum_singleton,hz₂,show (0:ℝ)^2 = 0 by norm_num,zero_sub] at hz₁
  have hw : y+t • z = 0 := by
    by_contra h₀
    exact (neg_neg_of_pos (cost_pos hm.full hm.pos h₀)).ne hz₁
  have h₀ := congrArg (fun a => u ⬝ᵥ a) hw
  simp only [dotProduct_add,dotProduct_smul,hu',smul_zero,add_zero,dotProduct_zero] at h₀
  exact hs y hy hy' h₀

theorem witness_pair (hm : Minimum A w) (hr : 2 ≤ r)
    (hi : Wins A w I) (hx : x ≠ 0) (hg : gap A w I x = 0) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ (A *ᵥ x) i ≠ 0 ∧ (A *ᵥ x) j ≠ 0 := by
  classical
  have hp := (cost_pos hm.full hm.pos hx).trans_le (hi x)
  have hne : ∃ i ∈ I, (A *ᵥ x) i ≠ 0 := by
    by_contra! h
    exact hp.ne' (sum_eq_zero fun i hi => sq_eq_zero_iff.mpr (h i hi))
  obtain ⟨i,hI,hn⟩ := hne
  by_contra! h
  have hz (j) (hj : j ∈ I) (hj' : j ≠ i) : (A *ᵥ x) j = 0 :=
    h i hI j hj hj'.symm hn
  obtain ⟨y,hy⟩ := single_gain hm hr i
  let t := -(A *ᵥ y) i / (A *ᵥ x) i
  have he := gap_translate (fun z => sub_nonneg.mpr (hi z)) hg y t
  have hh : (A *ᵥ (y+t • x)) i = 0 := by
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      show t * (A *ᵥ x) i = -(A *ᵥ y) i from div_mul_cancel₀ _ hn,add_neg_cancel]
  have hs : (∑ j ∈ I.erase i, ((A *ᵥ (y+t • x)) j)^2) =
      ∑ j ∈ I.erase i, ((A *ᵥ y) j)^2 := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨ha,hb⟩ := mem_erase.mp hj
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,hz j hb ha,smul_zero,add_zero]
  rw [gap,gap,← add_sum_erase I _ hI,← add_sum_erase I (fun j => ((A *ᵥ y) j)^2) hI,
    hh,hs] at he
  have hq : 0 ≤ cost A w (y+t • x) := sum_nonneg fun i _ =>
    mul_nonneg (hm.pos i).le (sq_nonneg _)
  linarith only [he,hy,hq]

end RA18.Weight.Universal
