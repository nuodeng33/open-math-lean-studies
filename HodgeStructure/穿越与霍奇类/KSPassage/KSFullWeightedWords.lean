import KSFullLevelReindex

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

def group (A : Weight M) : Weight (KSBar.Group M) :=
  KSLevel.total (fun w j => A (j+w.1))

theorem atomHere {n : ℕ} (w : Word) {i : ℤ} {x : M} (h : x ∈ A (i+n)) :
    atom n w x ∈ group A i :=
  KSLevel.single (fun t : KSBar.Basis => fun j => A (j+t.1)) (segment n w) i h

theorem singleton (A : Weight M) (n : ℕ) (w : Word) :
    Hom A (group A) (-(n:ℤ)) (atom n w) := by
  constructor
  · intro r x
    exact (Finsupp.smul_single r _ x).symm
  intro i x v
  apply atomHere
  rwa [show i + -(n:ℤ) + n=i by omega]

theorem any (F : KSBar.Group M →+ N)
    (h : ∀ (n : ℕ) (w : Word), Hom A B (d-(n:ℤ)) (F.comp (atom n w))) :
    Hom (group A) B d F := by
  refine KSLevel.sumRule (G:=fun (t : KSBar.Basis) j => A (j+t.1)) F ?_
  intro t
  have u := h t.1 (KSBar.read t)
  rw [KSBar.atom,KSBar.reconstruct] at u
  refine ⟨u.scales,?_⟩
  intro i x p
  have q := u.degree _ _ p
  rw [show i+(t.1:ℤ)+(d-(t.1:ℤ))=i+d by omega] at q
  exact q

theorem folded {f : M →+ N} (h : Hom A B d f) :
    Hom (group A) (group B) d (KSBar.over f) := by
  apply any
  intro n w
  have q := ((singleton B n w).comp h).equal (show d+(-(n:ℤ))=d-n by omega)
  exact q.agrees (fun x => (KSBar.overAt _ _ _ _).symm)

end
end KSWeighted