module

public import LogRank.RelayReadLoss

/-! The pull at a good position is chosen before fixing the orthonormal basis.
The exceptional positions are charged to the entropy of the given mask. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RelayRead

open Finset Matrix Angle SlotEntropy
open scoped Classical

variable {m d k : ℕ} {I : Type} [Fintype I]

def Good (P : Matrix (Fin m → Paths.Bits d) I ℝ) (q : Fin m) : Prop :=
  ∃ e : Paths.Bits d → (Fin m → Paths.Bits d) → (Fin m → Paths.Bits d),
    (∀ z u, e z u q = z) ∧
    ∀ a : Unit → Paths.Bits d → Paths.Bits d → ℝ, SlotMix.Family a →
      SlotMix.deviation (SlotMix.rowsAt a (Fin m → Paths.Bits d))
        (SlotMix.samples P (fun z => e z.2)) ≤ 1/4

theorem list_bound {P : Matrix (Fin m → Paths.Bits d) I ℝ}
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hr : P.rank ≤ 2^k) :
    (univ.filter fun q => ¬ Good P q).card ≤ 2^18 * (k+1) := by
  obtain ⟨p,T,he,ht,hg,hs⟩ := SlotEntropy.bound P hp hr
  have hw (q : Fin m) (i : Paths.Bits d) :
      T q i * T q i = density (P.submatrix (p q i) id) := hg q i
  have hm (q : Fin m) (i : Paths.Bits d) : mass (T q i) = 1 := by
    rw [mass, Angle.sym (ht q i), hw]
    exact density_trace fun u => hp (p q i u)
  let B := univ.filter fun q => ¬ Good P q
  have hc : (B.card : ℝ) * (1/32768) ≤ 2 * (1+(k:ℝ)) := by
    calc
      _ = ∑ _q ∈ B, (1/32768 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ B, SlotEntropy.loss (T q) := by
        refine sum_le_sum fun q hq => le_of_not_ge fun h => ?_
        exact (mem_filter.mp hq).2 ⟨p q,he q,fun _ ha => one_basis ha (ht q) (hm q) (hw q) h⟩
      _ ≤ ∑ q, SlotEntropy.loss (T q) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ B)
          (fun q _ _ => (root_close (ht q) (hm q)).1)
      _ ≤ _ := hs
  have h : (B.card : ℝ) ≤ 2^18 * ((k:ℝ)+1) := by linarith only [hc,Nat.cast_nonneg (α := ℝ) k]
  exact_mod_cast h

end LogRank.RelayRead
