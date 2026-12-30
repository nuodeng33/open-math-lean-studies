import KSFinalIlWitness

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

variable {A V : Type*} [AddCommGroup V]

/-- A short list of local bilinear evaluations certifies the change
of basis, with no exterior-power projector and no scalar division. -/
structure Rules (ι M A V : Type*) [DecidableEq ι] [AddCommGroup M] [AddCommGroup V] where
  read : A → Finset ι → M
  valid : A → Finset ι → ℕ → Prop
  change : ∀ {e S k}, valid e S (k+1) → ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    ∃ i j l, valid i ((S.erase a).erase b) k ∧
             valid j ((S.erase a).erase b) k ∧
             valid l ((S.erase a).erase b) k ∧
             ∀ J ⊆ (S.erase a).erase b, J.card = k →
             ∃ (B : V →+ V →+ M) (x y z w : V),
              read e (insert a J) = B x y ∧ read e (insert b J) = B z w ∧
              read i J = B (x+z) (y-w) ∧ read j J = B x w ∧ read l J = B z y

theorem Rules.expansion (R : Rules ι M A V) {e : A}
    (he : R.valid e S (k+1)) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ i j l, R.valid i ((S.erase a).erase b) k ∧
             R.valid j ((S.erase a).erase b) k ∧
             R.valid l ((S.erase a).erase b) k ∧
             ∀ J ⊆ (S.erase a).erase b, J.card = k →
                (R.read i J + R.read j J) - R.read l J =
                  R.read e (insert a J) - R.read e (insert b J) := by
  obtain ⟨i,j,l,hi,hj,hl,hs⟩ := R.change he a ha b hb hab
  refine ⟨i,j,l,hi,hj,hl,?_⟩
  intro J hJ hc
  obtain ⟨B,x,y,z,w,hx,hz,h₁,h₂,h₃⟩ := hs J hJ hc
  rw [hx,hz,h₁,h₂,h₃]
  exact (paired_difference B x y z w).symm

theorem symplectic_reconstruction (R : Rules ι M A V)
    {Q : ℕ → AddSubgroup M} (hq : Monotone Q)
    (hall : ∀ {e T j}, R.valid e T j → ∀ J ⊆ T, J.card = j → R.read e J ∈ Q j)
    {e : A} (he : R.valid e S k) :
    ∃ g, Polynomial (paired Q k) g ∧ ∀ J ⊆ S, J.card = k → g J = R.read e J := by
  let F : Frames ι M A := ⟨R.read,R.valid,fun he _ ha _ hb hab ↦ R.expansion he ha hb hab⟩
  have h : Obeys F Q := hall
  exact h.reconstruct hq he

end IntegralLimit
end KSFinal
