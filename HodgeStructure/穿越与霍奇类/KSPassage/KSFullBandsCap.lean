import KSFullBandsCoefficient

namespace KSBands
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

open KSUnary (Word)
open KSBar (atom)
variable {S : V → KSBar.Complex M} {T : V → KSBar.Complex N} {W : V → KSBar.Complex R}
    {K : ∀ z, KSModel.Tensor (S z) (T z) (W z)}

variable {F : V → ℕ → Word → R}

def normal (F : V → ℕ → Word → R) :=
  (∀ z q, KSUnary.order q (F z q)) ∧ ∀ p q w, FiniteAt p (fun z => F z q w)

omit [Module ℂ M] in
theorem cap (h : Stable K) (u : normal F) (d n : ℕ) (w : Word) (x : M) :
    FiniteAt p (fun z =>
      KSCap.cap (S z) d ((K z).observe (F z) d) (atom n w x)) := by
  have c (z : V) : KSUnary.order d ((K z).observe (F z) d) :=
    fun t s e => congrArg (K z).read (u.1 z d t s e)
  have r (z : V) := KSCap.evaluate (S z) (c z) n w x
  simp_rw [r]
  by_cases a : d ≤ n
  · simp only [ite_eq_left a]
    exact (bars (n:=n-d) (w:=KSUnary.advance d w)
      (h.coefficient d x (u.2 p d w))).integer _
  simp only [ite_eq_right a]
  exact .constant _

omit [Module ℂ M] in
theorem row (h : Stable K) (u : normal F) (d n : ℕ) (w : Word) (x : M) :
    FiniteAt p (fun z => (K z).realizes d (F z) (atom n w x)) := by
  simp_rw [KSModel.Tensor.realizes,KSSeries.evaluated]
  exact KSRegular.sum (Finset.range d) _ (fun i _ => cap h u i n w x)

theorem equivalent (h : Stable K) (u : normal F) (d : ℕ)
    (l : KSRegular.linear (fun z => (K z).realizes d (F z))) :
    localMap (fun z => (K z).realizes d (F z)) := by
  apply extension l
  intro p t x
  have r := row (p:=p) h u d t.1 (KSBar.read t) x
  rw [KSBar.atom,KSBar.reconstruct] at r
  exact r

end
end KSBands