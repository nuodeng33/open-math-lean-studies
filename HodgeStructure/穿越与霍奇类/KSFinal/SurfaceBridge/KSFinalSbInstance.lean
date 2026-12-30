import KSFinalSbRobust

namespace KSFinal
noncomputable section
namespace SurfaceBridge
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {A : Type} [AddCommMonoid A] {C : A→ℕ→Prop} {N : ℕ} {X : Fin (N+1)→A}

variable {r : ℕ} {W : Tag r→Word}

theorem fee_read (h : Family r W) (j : Tag r) :
    ∃ p : Quotes (Build (depth r)), ∀ i, quote p (W i)=if i=j then 0 else 1 := by
  let p : Quotes (Build (depth r)) :=
    ⟨fun S => (payoff (skip j) S:ℝ),
      fun _ _ => by simp,
      fun S n h => by
        have hx : payoff (skip j) S≤(n:ℤ) := (le_abs_self _).trans (h.lower (skip_test j))
        change ((payoff (skip j) S:ℤ):ℝ)≤(n:ℝ)
        exact_mod_cast hx⟩
  refine ⟨p,?_⟩
  intro i
  change (payoff (skip j) (W i):ℝ)=_
  rw [h.read]
  split <;> simp

theorem rest_packet (W : Tag r → Word) (j : Tag r) :
    rest W j=packet W (fun i => if i=j then 0 else 1) := by
  rw [packet,← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [ite_true,zero_smul,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ite_eq_right (Finset.mem_erase.mp hi).1,one_smul]

theorem assemble (h : Family r W) (j : Tag r) :
    Build (depth r) (rest W j) (r+1) := by
  rw [rest_packet]
  have hh := h.direct (fun i => if i=j then 0 else 1)
  rw [← Finset.sum_erase_add _ (fun i => if i=j then 0 else 1) (Finset.mem_univ j)] at hh
  have he : (∑ i∈Finset.univ.erase j, if i=j then (0:ℕ) else 1) =
      ∑ _i∈Finset.univ.erase j, (1:ℕ) :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
  simpa [he,Tag] using hh

theorem dyadic_data (h : Family r W) : Data (Build (depth r)) W :=
  ⟨h.one,h.compact,assemble h,fee_read h⟩

open StructureCompetition SpectralMenu SupportChoice

theorem dyadic_intrinsic (h : Family r W) (ε : ℝ) {j : ℕ} (hj : 0<j) :
    Intrinsic (OK (Build (depth r)) W ε) j (if threshold (r+2) j ε then 0 else 1) :=
  ((dyadic_data h).robust ε hj).1

theorem dyadic_sharing (h : Family r W) (ε : ℝ) (i j : Tag r) (hne : i≠j) :
    (∃ p, OK (Build (depth r)) W ε p i ∧ OK (Build (depth r)) W ε p j) ↔ 1/2≤ε :=
  (dyadic_data h).half i j hne ε

end SurfaceBridge
end
end KSFinal
