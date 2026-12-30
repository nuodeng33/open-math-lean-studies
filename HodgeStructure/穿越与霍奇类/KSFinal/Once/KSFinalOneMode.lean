import KSFinalMarker

namespace KSFinal
noncomputable section

open Polynomial
namespace Forms

variable {K I N : Type*} [Field K] [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K] (F : Family K I (Square K N))
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

variable (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : Fintype.card N = 32) (hd : Fintype.card I = 9)
include hf hn hd

theorem on_one_mode (j : I) (a : K) (B : TraceFrame F.Z (tr K N) 4)
    (s : Finset I) (x : Square K N)
    (hx : F.signs s x) (he : (adjoint C hc).ρ x = x) :
    B.average (lineMask (F.E j) (F.ν j) (readWeight F C hc j a x + (4-2*a) • x)) =
      (48:K) • (eraseAxis F j).proj (tr K N) x := by
  classical
  have h' := fun i => (adjoint_fixed C hc _).mpr (hf i)
  have hpar : s.card % 2 = 0 ∨ x = 0 := by
    by_cases h : s.card%2=0
    · exact Or.inl h
    exact Or.inr (F.nine_odd (adjoint C hc) h' (F.common_scalar C hc h' (Or.inr hd) hn)
      hd s x hx (by omega))
  rcases hpar with hpar | rfl
  · rw [response_value F C hc hf hn hd j a s x hx he,← add_smul,map_smul,
      F.line_sign j s x hx,target_value F C hc hf hn hd j s x hx he]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj,map_smul,F.word_average C hc h' hd hn B s x hx he hpar]
      have hl := Finset.card_le_univ s
      have hp := Finset.card_pos.mpr ⟨j,hj⟩
      have hcases : s.card = 2 ∨ s.card = 4 ∨ s.card = 6 ∨ s.card = 8 := by omega
      rcases hcases with h|h|h|h <;>
        norm_num [weightEigenvalue,h,hj,Family.revSign]
    · rw [ite_eq_right hj]
      simp [hj]
  · simp

end Forms

end
end KSFinal
