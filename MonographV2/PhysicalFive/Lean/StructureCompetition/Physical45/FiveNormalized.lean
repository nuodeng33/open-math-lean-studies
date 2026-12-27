
module
public import StructureCompetition.Physical45.FiveLine
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
def markTarget (v : ℝ) (n : ℕ) := quintic 1 n + v*(sextic 1 n-quintic 1 n)
def matchLower (d : Thirteen) (v : ℝ) (n : ℕ) := arm (shared5 1) d v n = markTarget v n
private theorem rescale {z : Marks45.Chart} (h : Incidence z fiveTarget) {v : ℝ} (hv : root z v)
  (n : ℕ) (hn : n<48) :
 arm (shared5 (z.1 0)) (scaled (z.1 0) (unscaled (z.1 0) (interpolate z v))) v n =
 quintic (z.1 0) n+v*(sextic (z.1 0) n-quintic (z.1 0) n) := by
 rw [scale_eq (k_ne h.k),← h.shared]
 exact h.five_arm hv n hn
def lowerIndices : List ℕ := [0,1,2,3,4,12,13,14,15,24,25,26,27]
private theorem normalize_lower {k v : ℝ} {d : Thirteen} (hk : k≠0)
 (HS : ∀ n : ℕ, n<48 → arm (shared5 k) (scaled k d) v n =
     quintic k n+v*(sextic k n-quintic k n)) : ∀ n ∈ lowerIndices, matchLower d v n := by
  intro n hn
  simp only [lowerIndices,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have E := HS 0 (by decide)
    unfold matchLower markTarget
    rw [arm_0] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    exact E
  · have E := HS 1 (by decide)
    unfold matchLower markTarget
    rw [arm_1] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    exact E
  · have E := HS 2 (by decide)
    unfold matchLower markTarget
    rw [arm_2] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    exact E
  · have E := HS 3 (by decide)
    unfold matchLower markTarget
    rw [arm_3] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    exact E
  · have E := HS 4 (by decide)
    unfold matchLower markTarget
    rw [arm_4] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    exact E
  · have E := HS 12 (by decide)
    unfold matchLower markTarget
    rw [arm_12] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    apply mul_left_cancel₀ (a:=k) hk
    linear_combination E
  · have E := HS 13 (by decide)
    unfold matchLower markTarget
    rw [arm_13] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    apply mul_left_cancel₀ (a:=k) hk
    linear_combination E
  · have E := HS 14 (by decide)
    unfold matchLower markTarget
    rw [arm_14] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    apply mul_left_cancel₀ (a:=k) hk
    linear_combination E
  · have E := HS 15 (by decide)
    unfold matchLower markTarget
    rw [arm_15] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    apply mul_left_cancel₀ (a:=k) hk
    linear_combination E
  · have E := HS 24 (by decide)
    unfold matchLower markTarget
    rw [arm_24] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    apply mul_left_cancel₀ (a:=k^2) (pow_ne_zero 2 hk)
    linear_combination E
  · have E := HS 25 (by decide)
    unfold matchLower markTarget
    rw [arm_25] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    apply mul_left_cancel₀ (a:=k^2) (pow_ne_zero 2 hk)
    linear_combination E
  · have E := HS 26 (by decide)
    unfold matchLower markTarget
    rw [arm_26] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    apply mul_left_cancel₀ (a:=k^2) (pow_ne_zero 2 hk)
    linear_combination E
  · have E := HS 27 (by decide)
    unfold matchLower markTarget
    rw [arm_27] at E ⊢
    norm_num [scaled,shared5,sextic,quintic] at E ⊢
    apply mul_left_cancel₀ (a:=k^2) (pow_ne_zero 2 hk)
    linear_combination E

theorem Incidence.five_lower {z : Marks45.Chart} (h : Incidence z fiveTarget)
 {v : ℝ} (hv : root z v) :
 let d := unscaled (z.1 0) (interpolate z v)
 d 0 = 31/100-2/5*v ∧ ∀ n ∈ lowerIndices, matchLower d v n := by
  refine ⟨?_, normalize_lower (k_ne h.k) (fun n hn => rescale h hv n hn)⟩
  change interpolate z v 0=_
  rw [h.five_line hv];ring
#print axioms Incidence.five_lower
end
end StructureCompetition.Physical45.Radial

