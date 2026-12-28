module

public import LogRank.ShiftAverage

/-! A logarithmic list of simultaneous difference tests for an entire real subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable [Nonempty Y] [Nonempty I] {T : I → Y → Y} {U : Angle.Functions Y}

/-- One common list distinguishes a nonzero vector from a constant function
through its differences. No group law or injectivity is assumed. -/
theorem distinguish (ht : Uniform T) (hu : Centered U) (hd : finrank ℝ U < 2^k) :
    ∃ s : Fin k → I, ∀ w ∈ U, (∀ j y, w (T (s j) y) = w y) → w = 0 := by
  induction k generalizing U with
  | zero =>
    rw [pow_zero,Nat.lt_one_iff,Submodule.finrank_eq_zero] at hd
    exact ⟨Fin.elim0, fun _ hw _ => by simpa [hd] using hw⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := halve ht hu
    have hm : finrank ℝ (fixed U (T i)) < 2 ^ k := by
      rw [pow_succ] at hd
      omega
    have hf : Centered (fixed U (T i)) := fun w hw => hu w (fixed_iff.mp hw).1
    obtain ⟨s,hs⟩ := ih hf hm
    refine ⟨Fin.cons i s,fun w hw h => hs w ?_ ?_⟩
    · exact fixed_iff.mpr ⟨hw,by simpa using h 0⟩
    intro j
    simpa using h j.succ

def zeroSpace (W : Angle.Functions Y) : Angle.Functions Y :=
  W ⊓ LinearMap.ker (∑ y, (LinearMap.proj y : (Y → ℝ) →ₗ[ℝ] ℝ))

omit [Nonempty Y] in
theorem zeroSpace_iff {w : Y → ℝ} :
    w ∈ zeroSpace U ↔ w ∈ U ∧ ∑ y, w y = 0 := by
  simp [zeroSpace,LinearMap.mem_ker,LinearMap.sum_apply]

theorem separate (ht : Uniform T) (hd : finrank ℝ U < 2^k) :
    ∃ s : Fin k → I, ∀ w ∈ U, (fun _ => (1:ℝ)) ∈ U →
      (∀ j y, w (T (s j) y) = w y) → ∀ y z, w y = w z := by
  have hc : Centered (zeroSpace U) := fun _ hw => (zeroSpace_iff.mp hw).2
  have hm : finrank ℝ (zeroSpace U) ≤ finrank ℝ U :=
    Submodule.finrank_mono inf_le_left
  obtain ⟨s,hs⟩ := distinguish ht hc (hm.trans_lt hd)
  refine ⟨s,?_⟩
  intro w hw h1 hi y z
  let c := (∑ a, w a) / Fintype.card Y
  have hsub : w - c • (fun _ => (1:ℝ)) ∈ zeroSpace U := by
    refine zeroSpace_iff.mpr ⟨U.sub_mem hw (U.smul_mem c h1),?_⟩
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,sum_sub_distrib,
      sum_const,card_univ,nsmul_eq_mul,c]
    rw [mul_div_cancel₀ _ (by positivity : (Fintype.card Y:ℝ) ≠ 0),sub_self]
  have h := sub_eq_zero.mp (hs _ hsub (by intro j a; simp [hi]))
  exact (congrFun h y).trans (congrFun h z).symm

end LogRank.Translates
