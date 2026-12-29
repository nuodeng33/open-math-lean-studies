module

public import LogRank.PairMomentLimit

/-! For an intersection of neighborhoods the fourth moment splits into two positive expressions. This keeps the squared coefficient on one sample. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairMoment

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Z] {z u v : Matrix X Z ℝ} {g h : X → ℝ}
  {P Q M : Matrix Z Z ℝ}

def charge (u : Matrix X Z ℝ) (g h : X → ℝ) :=
  mean fun x => (g x * h x^2)*mean (fun y => g y*(u x ⬝ᵥ u y)^2)

theorem exchange (hg : ∀ i, 0 ≤ g i) (u v : Matrix X Z ℝ) (h : X → ℝ) :
    2*mass (outer u v (fun i => g i*h i)) ≤ charge u g h + charge v g h := by
  have hv : charge v g h = mean (fun x => mean (fun y =>
      g y * h y^2 * (g x*(v x ⬝ᵥ v y)^2))) := by
    rw [charge,PairLaw.swap]
    apply eq_of
    intro x
    rw [← times]
    exact eq_of fun y => by rw [dotProduct_comm (v x)]
  rw [fourth,hv,charge,← times,← plus]
  apply PairLaw.mono
  intro x
  rw [← times,← times,← plus]
  apply PairLaw.mono
  intro y
  linarith only [mul_nonneg (mul_nonneg (hg x) (hg y))
    (sq_nonneg (h x*(u x ⬝ᵥ u y)-h y*(v x ⬝ᵥ v y)))]

omit [Fintype X] in
theorem projected (hp : Ortho P) (x y : X) :
    (send P z x) ⬝ᵥ (send P z y) = z x ⬝ᵥ P *ᵥ z y := by
  change P *ᵥ z x ⬝ᵥ P *ᵥ z y = _
  rw [hp.inner (P *ᵥ z x),mulVec_mulVec,hp.sq,hp.inner]

theorem level (hp : Ortho P) (g : X → ℝ) (x : X) :
    mean (fun y => g y*(send P z x ⬝ᵥ send P z y)^2) =
      quad (outer (send P z) (send P z) g) (z x) := by
  rw [quad,link]
  apply eq_of
  intro y
  rw [projected hp,pow_two]
  rfl

end LogRank.PairMoment
