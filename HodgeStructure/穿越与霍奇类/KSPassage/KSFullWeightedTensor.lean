import KSFullWeightedCap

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

variable {W : KSBar.Complex P}

def balanced (A : Weight M) (B : Weight N) (C : Weight P) (L : KSModel.Tensor S T W) :=
  ∀ i x, x ∈ C i → Hom A B i (L.read x)

def pure (C : Weight P) (d : ℤ) (u : ℕ → Word → P) :=
  (∀ p, order p (u p)) ∧ ∀ (p : ℕ) w, u p w ∈ C (d-p)

/-- Integer degree of the actual cap action, including complex linearity. -/
theorem acts (h : Compatible A S) {L : KSModel.Tensor S T W}
    (k : balanced A B C L) {u : ℕ → Word → P} (e : pure C d u)
    (n : ℕ) : Hom (group A) (group B) d (L.realizes n u) :=
  total h (L.observe u) (fun p a b t => congrArg L.read (e.1 p a b t))
    (fun p w => k _ _ (e.2 p w)) n

theorem lifts (A : Weight M) (i : ℤ) {x : M} (a : x ∈ A i) (v : S.d x = 0) :
    ∃ z, z ∈ group A i ∧ S.D z=0 ∧ KSBar.augmentation z=x := by
  have e := (unit A).degree _ _ a
  rw [add_zero] at e
  exact ⟨_,e,by rw [S.sectionMap,v,map_zero],KSBar.round _⟩

end
end KSWeighted