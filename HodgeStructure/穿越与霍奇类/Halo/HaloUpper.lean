import HaloMate
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable [FiniteDimensional k A]

theorem two_sides (P : Ideal (Mirror k A)) (m : Ideal A) :
    need k (gate k m) P ≤ need k m (head P) + need k m (mate (gate k m • P)) := by
  have h1 := dual_size P
  have h2 := dual_size (gate k m • P)
  have h3 := rank_at m P
  have h4 := inc k (inside P m)
  have h5 := total k m (mate (gate k m • P))
  omega

def widthR (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A] (m : Ideal A)
    (r : ℕ) := ∀ P : Ideal (Mirror k A), need k (gate k m) P ≤ r

theorem upper {m : Ideal A} {r : ℕ} (h : sides k m r) : widthR k m r :=
  fun P => (two_sides P m).trans (h _ _ (orthogonal P m))

end Mirror
end
end Sections
