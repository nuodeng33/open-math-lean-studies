import KSFinalRead

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]


namespace Family
variable {J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Invertible (2:K)] [CharZero K] [Nontrivial A]
    (F : Family K I A) (G : Family K J A) (L : A →ₗ[K] K)
    (hL : ∀ x y, L (x*y) = L (y*x)) {m : ℕ} (hm : L 1 = m) (hn : 4 < m)
    (R : Adjoint K A) (hf : ∀ i, R.ρ (F.E i) = F.E i) (hg : ∀ i, R.ρ (G.E i) = G.E i)
    (he : F.response L * R.mask = G.response L * R.mask)
include hL hm hn he

theorem size_bound (hg : ∀ i, R.ρ (G.E i) = G.E i) : Fintype.card J ≤ Fintype.card I := by
  by_contra h
  have hp : 0 < Fintype.card J := by omega
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hp
  have h₁ := DFunLike.congr_fun he (G.E j)
  change F.response L (R.mask (G.E j)) = G.response L (R.mask (G.E j)) at h₁
  rw [R.mask_fixed (hg j), G.response_eigen L hL hm hn] at h₁
  exact h (F.no_larger_level L hL hm hn _ (by omega) (G.E j) (G.isUnit j).ne_zero h₁).ge

include hf hg

theorem identify (hR : ∀ x, L (R.ρ x) = L x) :
    Fintype.card I = Fintype.card J ∧ F.proj L = G.proj L ∧
    Submodule.span K (Set.range F.E) = Submodule.span K (Set.range G.E) := by
  have hd := le_antisymm (G.size_bound F L hL hm hn R he.symm hf)
    (F.size_bound G L hL hm hn R he hg)
  have h1 := F.read_axes L hL hm hn R hf hR
  rw [hd,he,G.read_axes L hL hm hn R hg hR] at h1
  have hp := smul_right_injective _ (filter_ne _ _ (signal_separated m _ hn)) h1
  have hne : L 1 ≠ 0 := by rw [hm]; exact Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hd,hp.symm,?_⟩
  rw [← F.proj_range L hL hne, ← G.proj_range L hL hne, hp]

end Family

namespace Forms

/-- The two observations determine the number of letters and their entire
    trace-orthogonal projection, even if the two index types are different. -/
theorem identifiable {J N : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype N] [DecidableEq N] [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (G : Family K J (Square K N))
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hg : ∀ j, (G.E j).transpose * C.val = C.val * G.E j)
    (hn : 4 < Fintype.card N) (h : packet F C = packet G C) :
    Fintype.card I = Fintype.card J ∧ F.proj (tr K N) = G.proj (tr K N) ∧
    Submodule.span K (Set.range F.E) = Submodule.span K (Set.range G.E) := by
  have h1 : tr K N 1 = (Fintype.card N:K) := Matrix.trace_one
  have hne : tr K N 1 ≠ 0 := by rw [h1]; exact Nat.cast_ne_zero.mpr (by omega)
  have h₀ := congrArg (measure C hc) h
  rw [observe_packet F C hc hf hne,observe_packet G C hc hg hne] at h₀
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  exact F.identify G (tr K N) Matrix.trace_mul_comm h1 hn (adjoint C hc)
    (fun i => (adjoint_fixed C hc _).mpr (hf i))
    (fun i => (adjoint_fixed C hc _).mpr (hg i)) h₀ (adjoint_trace C hc)

end Forms
end
end KSFinal
