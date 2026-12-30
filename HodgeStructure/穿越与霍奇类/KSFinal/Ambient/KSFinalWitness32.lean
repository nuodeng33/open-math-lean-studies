import KSFinalCommonCenter

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

open Forms
namespace Family
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 8 ∨ Fintype.card I = 9) (hn : Fintype.card N = 32)

include hd hn hf

theorem signed_word (t : Finset I) :
    ∃ x : Square K N, x ≠ 0 ∧ (adjoint C hc).ρ x = x ∧ F.signs (label t) x := by
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  have hsign : revSign K t.card = 1 ∨ revSign K t.card = -1 :=
    mul_self_eq_one_iff.mp (revSign_sq _)
  rcases hsign with hpos|hneg
  · refine ⟨(F.word t).val,(F.word t).isUnit.ne_zero,?_,fun i => F.word_sign i t⟩
    rw [F.reverse_word (adjoint C hc) hf,hpos,one_smul]
  · obtain ⟨z,hz,hne,he⟩ := F.common_skew C hc hf hd hn
    refine ⟨(F.word t).val * z,?_,?_,fun i => F.translate_sign t ⟨z,hz⟩ i⟩
    · intro h
      exact hne ((F.word t).isUnit.mul_left_cancel (h.trans (mul_zero _).symm))
    · rw [Adjoint.reverse,he,F.reverse_word (adjoint C hc) hf,hneg,neg_one_smul,neg_mul_neg]
      exact (F.commute_letters z (fun i => (F.τ_fixed i z).mp ((F.mem_Z z).mp hz i))
        t.toList).symm

theorem selfadjoint_signs (s : Finset I) (h : Fintype.card I = 9 → s.card % 2 = 0) :
    ∃ x : Square K N, x ≠ 0 ∧ (adjoint C hc).ρ x = x ∧ F.signs s x := by
  rcases hd with hd|hd
  · have hv := F.signed_word C hc hf (Or.inl hd) hn (label s)
    rw [label_involutive (show Fintype.card I % 2 = 0 by rw [hd]) s] at hv
    exact hv
  · have hv := F.signed_word C hc hf (Or.inr hd) hn s
    rw [label,ite_eq_left (h hd)] at hv
    exact hv

end Family
end
end KSFinal
