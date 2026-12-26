module

public import RankCompetition.NR01.ShadowThreeRows

/-!
# The same sign of slack changes along a transverse direction
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

open Real
variable {U : Finset (Fin r)} {c : ℝ} {e f : Fin n}

def Scales (U : Finset (Fin r)) (t : Fin r) (x y : Fin n) (c : ℝ) :=
  ∀ s ∈ U, s ≠ t → F.H y s = c * F.H x s

omit [NeZero n] in
theorem transfer_slack (g : F.Gate U t a b) (h : F.Push U t i j)
    (hsc : F.Scales U t i j c) (he : F.B e ⊆ U) :
    slack n e j = c * slack n e i + F.U e t * F.H j t := by
  rw [← F.prod,← F.prod,← sum_erase_add _ _ (mem_univ t),← sum_erase_add _ (fun s => F.U e s * F.H i s)
    (mem_univ t),mem_active.mp (g.fixed _ h.src),mul_zero,add_zero,mul_sum]
  congr 1
  apply sum_congr rfl
  intro s hs
  by_cases u : s ∈ F.B e
  · rw [hsc _ (he u) (mem_erase.mp hs).1,mul_left_comm]
  have hz := not_not.mp (mt F.mem_B.mpr u)
  rw [hz,zero_mul,zero_mul,mul_zero]

theorem transfer_trace (g : F.Gate U t a b) (h : F.Push U t i j)
    (hsc : F.Scales U t i j c) (h1 : e+1 ∈ F.block U) (h2 : e+1+1 ∈ F.block U) :
    2*cos (theta n)*(1-cos (2*theta n)) =
      c * (2*cos (theta n)*(1-cos (2*theta n))) +
        (F.U e t + F.U (e+1+1) t - 2*cos (2*theta n)*F.U (e+1) t) * F.H j t := by
  have he := trace_slack e j
  rw [F.transfer_slack g h hsc ((F.B_right e).trans (F.mem_block.mp h1)),
    F.transfer_slack g h hsc ((F.B_right (e+1)).trans (F.mem_block.mp h2)),
    F.transfer_slack g h hsc ((F.B_left (e+1+1)).trans (F.mem_block.mp h2))] at he
  linear_combination -he + c * trace_slack e i

theorem expansion (g : F.Gate U t a b) (h : F.Push U t i j)
    (h1 : e+1 ∈ F.block U) (h2 : e+1+1 ∈ F.block U)
    (hx : x ∈ F.block U) (hmin : slack n a x = cos (theta n) - cos (3*theta n))
    (hpos : 0 < slack n a x)
    (hsc : F.Scales U t i j c) : 1 ≤ c := by
  obtain ⟨y,hy⟩ := F.push_exists g hx
  obtain ⟨d',hd',hd⟩ := F.push_scales g hy
  have hlambda : slack n a y = d' * slack n a x := by
    rw [F.transfer_slack g hy hd (g.left.trans (erase_subset _ _))]
    have hzero : F.U a t = 0 := by
      by_contra hn
      exact notMem_erase _ _ (g.left (F.mem_B.mpr hn))
    rw [hzero,zero_mul,add_zero]
  have hle : 1 ≤ d' := by
    have hp : 0 < slack n a y := hlambda.symm ▸ mul_pos hd' hpos
    have hq := minimum_slack F.size hp
    rw [← hmin,hlambda] at hq
    exact le_of_mul_le_mul_right (by rw [one_mul];exact hq) hpos
  have ht := F.transfer_trace g hy hd h1 h2
  have hs := trace_pos F.size
  have hv : F.U e t + F.U (e+1+1) t - 2*cos (2*theta n)*F.U (e+1) t ≤ 0 := by
    have hy' : 0 < F.H y t := (F.nonneg _ _).lt_of_ne (fun e => hy.out (mem_active.mpr e.symm))
    apply le_of_mul_le_mul_right _ hy'
    rw [zero_mul]
    linarith [mul_le_mul_of_nonneg_right hle hs.le]
  have ht' := F.transfer_trace g h hsc h1 h2
  apply le_of_mul_le_mul_right _ hs
  rw [one_mul]
  linarith [mul_nonpos_of_nonpos_of_nonneg hv (F.nonneg j t)]

theorem expands (g : F.Gate U t a b) (h : F.Push U t i j)
    (h1 : e+1 ∈ F.block U) (h2 : e+1+1 ∈ F.block U)
    (hx : x ∈ F.block U) (hmin : slack n a x = cos (theta n) - cos (3*theta n))
    (hpos : 0 < slack n a x) (hf : F.B f ⊆ U) :
    slack n f i ≤ slack n f j := by
  obtain ⟨c,_,hsc⟩ := F.push_scales g h
  have he := F.expansion g h h1 h2 hx hmin hpos hsc
  rw [F.transfer_slack g h hsc hf]
  exact (le_mul_of_one_le_left ((upper n F.size).nonneg _ _) he).trans
    (le_add_of_nonneg_right (mul_nonneg (F.row_nonneg _ _) (F.nonneg _ _)))

end Joint

end RankCompetition.NR01.Odd.Cubic
