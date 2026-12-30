import KSFullWeightedAugment

namespace KSWeighted
open KSLevel KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {I J : Type} {A : ℤ → Submodule ℂ M} {B : ℤ → Submodule ℂ N}
  {C : ℤ → Submodule ℂ P} {d e : ℤ}

open KSBar (atom read segment)
open KSPlane (Δ)
variable {S : KSBar.Complex M} {T : KSBar.Complex N}

structure Compatible (A : Weight M) (S : KSBar.Complex M) : Prop where
  differential : Hom A A 1 S.d
  parity : Hom A A 0 S.P

theorem Compatible.ordinary (h : Compatible A S) :
    KSLevel.Complex A S.d := ⟨h.differential,S.zero⟩

theorem Compatible.resolution (h : Compatible A S) :
    KSLevel.Complex (group A) S.D :=
  ⟨(folded h.differential).plus (((edge A).comp (folded h.parity)).equal (zero_add _)),S.squareD⟩

theorem Compatible.cone (h : Compatible A S) :
    Hom (group A) (group A) (-1) S.cone :=
  ((contraction A).comp (folded h.parity)).equal (zero_add _)

theorem Compatible.grade (h : Compatible A S) (n : ℕ) :
    Hom A A 0 (KSCap.grade S n) := by
  induction n with
  | zero => exact KSLevel.identity _
  | succ n e => exact (h.parity.comp e).equal (zero_add _)

theorem slides (a : Δ) {f : M →+ N} (h : Hom A B 0 f) :
    Hom (group A) (group B) 0 (KSAction.slide a f) := by
  apply any
  intro n w
  have r := ((singleton B n (addAll (-a) w)).comp h).equal (show 0+(-(n:ℤ))=0-n by omega)
  exact r.agrees fun x => (KSAction.onAtom _ _ _ _ _).symm

theorem recodes (s t : Fin 6) (A : Weight M) :
    Hom (group A) (group A) 0 (KSRecode.switch s t) := by
  apply any
  intro n w
  have r := (singleton A n (KSSingle.transfer s t ∘ w)).equal (show -(n:ℤ)=0-n by omega)
  exact r.agrees (fun x => (KSRecode.generator _ _ _ _).symm)

end
end KSWeighted