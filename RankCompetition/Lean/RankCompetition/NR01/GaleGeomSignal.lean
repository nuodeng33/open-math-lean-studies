module

public import RankCompetition.NR01.GaleEvidence
public import RankCompetition.NR01.OddEnlarged
public import RankCompetition.NR01.TransferAlternation
public import RankCompetition.NR01.TransferScaleSubset
public import RankCompetition.NR01.ShadowSideOrder
public import RankCompetition.NR01.SubsetCircle

/-!
# Linear forms descending to the polygon
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n : ℕ} [NeZero n] {p : Pair n 9}


abbrev Form := (Label → ℝ) →ₗ[ℝ] ℝ

def kernel (p : Pair n 9) := p.space ⊓ p.image.ker

def Descends (p : Pair n 9) (q : Form) := ∀ z ∈ kernel p, q z = 0

def signal (p : Pair n 9) (q : Form) (j : Fin n) := q (p.H j)

def coef {I : Type*} [DecidableEq I] (q : (I → ℝ) →ₗ[ℝ] ℝ) (i : I) :=
  q (Pi.single i 1)

theorem expand_form {I : Type*} [Fintype I] [DecidableEq I]
    (q : (I → ℝ) →ₗ[ℝ] ℝ) (v : I → ℝ) :
    (∑ i, coef q i * v i) = q v := by
  calc
    _ = ∑ i, q (Pi.single i (v i)) := by
      apply sum_congr rfl
      intro i _
      have h : Pi.single i (v i) = v i • (Pi.single i 1 : I → ℝ) := by
        rw [← Pi.single_smul]
        simp
      rw [h,map_smul,smul_eq_mul,mul_comm]
      rfl
    _ = _ := by rw [← map_sum, Finset.univ_sum_single]

omit [NeZero n] in
theorem Descends.mem {q : Form} (h : Descends p q) : signal p q ∈ hull n := by
  by_contra hn
  obtain ⟨g,hg,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let w := ∑ j, coef g j • p.H j
  have hw : w ∈ kernel p := by
    refine ⟨p.space.sum_mem fun _ _ => p.space.smul_mem _ (p.H_mem _),?_⟩
    apply LinearMap.mem_ker.mpr
    unfold w
    rw [map_sum]
    funext i
    have hi : g (column i) ∈ (hull n).map g := Submodule.mem_map.mpr ⟨_,column_mem _,rfl⟩
    have he : g (column i) = 0 := by simpa [hzero] using hi
    rw [Pi.zero_apply,← he,← expand_form,Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    rw [map_smul,Pi.smul_apply,smul_eq_mul,p.image_H,column,column,Gon.symm]
  apply hg
  rw [← expand_form]
  have hz := h w hw
  simp only [w,map_sum,map_smul,smul_eq_mul] at hz
  exact hz

omit [NeZero n] in
theorem Descends.wave {q : Form} (h : Descends p q) (hn : 3 ≤ n) :
    AffineWave (signal p q) := wave_columns h.mem hn

omit [NeZero n] in
theorem circular {v : Fin n → ℝ} (h : v ∈ hull n) : Restriction.Circular id v := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [show column i = G i from funext fun j => Gon.symm j i]
    exact Restriction.circular_row i
  | zero => exact Restriction.Circular.zero _
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul t _ _ hx => exact hx.smul t

omit [NeZero n] in
theorem Descends.few {q : Form} (h : Descends p q) (hne : signal p q ≠ 0) :
    (univ.filter fun i => signal p q i = 0).card ≤ 2 :=
  (circular h.mem).few Function.injective_id hne


end RankCompetition.NR01.Gale
