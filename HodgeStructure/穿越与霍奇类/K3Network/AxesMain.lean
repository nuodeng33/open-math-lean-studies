import AxesTables

namespace KSAxes
open Matrix Module
variable {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

/-- Arbitrary two powers of the original isometries. The tables are supplied
only for positive even orders below the dimension of the ambient space. -/
theorem noCommon (Q F G : Matrix I I K) (U V : Matrix Unit I K) (a b : ℕ)
    (hodd : Odd (Fintype.card I)) (hs : Qᵀ = Q) (hq : Q.det ≠ 0)
    (hf : Fᵀ * Q * F = Q) (hg : Gᵀ * Q * G = Q)
    (hu : Detect F U) (hv : Detect G V) (hr : Clean Q F)
    (ha : Restore F a) (hb : Restore G b)
    (ht : ∀ m : ℕ, 0 < m → m < Fintype.card I → Even m → Separate Q F G m)
    (W : Submodule K (I → K)) (hw : Stable (F^a) W) (hx : Stable (G^b) W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hz : finrank K W = 0
  · exact Or.inl (Submodule.finrank_eq_zero.mp hz)
  by_cases h : finrank K W = Fintype.card I
  · exact Or.inr (W.eq_top_of_finrank_eq (by rw [Module.finrank_pi,h]))
  have le := W.finrank_le
  rw [Module.finrank_pi] at le
  have wa := restoreChart F (frame W) a ha (represent _ W hw)
  have wb := restoreChart G (frame W) b hb (represent _ W hx)
  exfalso
  by_cases he : Even (finrank K W)
  · exact forbid Q F G U V _ (frame W) hs hf hg hu hv hr he
      (ht _ (by omega) (by omega) he) (frameInj W) wa wb
  let Z := LinearMap.ker ((frame W)ᵀ * Q).mulVecLin
  have hd : finrank K W + finrank K Z = Fintype.card I := by
    simpa only [Fintype.card_fin] using kernelDim Q (frame W) hq (frameInj W)
  have hz' : Even (finrank K Z) := by
    rw [Nat.even_iff] at he ⊢
    rw [Nat.odd_iff] at hodd
    omega
  exact forbid Q F G U V _ (frame Z) hs hf hg hu hv hr hz'
    (ht _ (by omega) (by omega) hz') (frameInj Z)
    (represent F Z (perp Q F (frame W) hq hf (frameInj W) wa))
    (represent G Z (perp Q G (frame W) hq hg (frameInj W) wb))

end KSAxes
