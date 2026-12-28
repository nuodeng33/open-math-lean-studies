module

public import LogRank.LiftCompressDistinct

/-! Compression to degree s on all sums of at most s lifted points.
The matrix on coefficients is fixed and therefore sends continuous paths to continuous paths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Matrix Jet
open scoped Classical

variable {I : Type} [Fintype I] {b d s : ℕ}

theorem word_compressed (hs : 1 ≤ s) (hd : s ≤ d) (w : Key I b) (hw : w ≠ empty I b) :
    ∃ u : Key (Key I b) d → ℝ, DegreeLE u s ∧ u (empty (Key I b) d) = 0 ∧
      ∀ h, h ≤ s → ∀ x : Fin h → I → ℝ,
        Jet.eval (∑ i, liftPoint b (x i)) ⬝ᵥ u = Jet.eval (∑ i, x i) w := by
  obtain ⟨u,hu,he⟩ := Blocks.word_with_blocks hd w.val []
    (by simp [Blocks.proper]) (by simpa only [Blocks.total,List.map_nil,List.sum_nil,zero_add]
      using w.property)
  have hv (h : ℕ) (hh : h ≤ s) (x : Fin h → I → ℝ) :
      Jet.eval (∑ i, liftPoint b (x i)) ⬝ᵥ u = Jet.eval (∑ i, x i) w := by
    rw [he h hh x]
    simp only [Blocks.distinct,one_mul]
    rfl
  refine ⟨u,hu,?_,hv⟩
  have hz := hv 1 hs (fun _ => 0)
  simp only [liftPoint_zero,sum_const_zero,eval_zero,one_dot] at hz
  simpa only [Jet.one,ite_eq_right hw] using hz

theorem compress_path (hs : 1 ≤ s) (hd : s ≤ d) {P : ℝ → Key I b → ℝ}
    (hc : Continuous P) (h0 : ∀ t, P t (empty I b) = 0) :
    ∃ F : ℝ → Key (Key I b) d → ℝ, Continuous F ∧
      (∀ t, DegreeLE (F t) s) ∧ (∀ t, F t (empty (Key I b) d) = 0) ∧
      ∀ t (h : ℕ), h ≤ s → ∀ x : Fin h → I → ℝ,
        Jet.eval (∑ i, liftPoint b (x i)) ⬝ᵥ F t = Jet.eval (∑ i, x i) ⬝ᵥ P t := by
  have hrow (w : Key I b) :
      ∃ u : Key (Key I b) d → ℝ, DegreeLE u s ∧ u (empty (Key I b) d) = 0 ∧
        (w ≠ empty I b → ∀ h, h ≤ s → ∀ x : Fin h → I → ℝ,
          Jet.eval (∑ i, liftPoint b (x i)) ⬝ᵥ u = Jet.eval (∑ i, x i) w) := by
    by_cases hw : w = empty I b
    · exact ⟨0,fun _ _ => rfl,rfl,fun hn => (hn hw).elim⟩
    obtain ⟨u,hu,hz,hv⟩ := word_compressed hs hd w hw
    exact ⟨u,hu,hz,fun _ => hv⟩
  choose W hdeg hzero hval using hrow
  refine ⟨fun t => ∑ w, P t w • W w,?_,?_,?_,?_⟩
  · apply continuous_finsetSum
    intro w _
    exact ((continuous_apply w).comp hc).smul (continuous_const (y := W w))
  · intro t a ha
    dsimp only
    rw [Finset.sum_apply]
    exact sum_eq_zero fun w _ => by rw [Pi.smul_apply,hdeg w a ha,smul_zero]
  · intro t
    dsimp only
    rw [Finset.sum_apply]
    exact sum_eq_zero fun w _ => by rw [Pi.smul_apply,hzero w,smul_zero]
  intro t h hh x
  rw [dotProduct_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [dotProduct_smul,smul_eq_mul]
  by_cases hw : w = empty I b
  · rw [hw,h0,zero_mul,mul_zero]
  rw [hval w hw h hh x,mul_comm]

end LogRank.NilTest
