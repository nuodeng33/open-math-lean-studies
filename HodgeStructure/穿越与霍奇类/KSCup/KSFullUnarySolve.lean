import KSFullUnaryRepresentation

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M : Type} [AddCommGroup M]
namespace Pair
variable (E : Pair M)

def extendsAt (x : M) := ∀ u, ∃ b c, E.l b + E.r c = x - E.move u x

theorem nextPair {x : M} {b c : Δ → M}
    (h : ∀ u, E.l (b u) + E.r (c u) = x-E.move u x) (u v : Δ) :
    E.l (E.toAction.one b u v) + E.r (E.toAction.one c u v) = 0 := by
  calc
    _ = E.toAction.one (fun a => E.l (b a) + E.r (c a)) u v := by
      simp only [Action.one,map_add,map_sub,E.left,E.right]
      abel
    _ = 0 := by rw [funext h];exact E.toAction.cancels _ _ _

theorem final {c : Δ → M} {d : Δ → Δ → M}
    (h : ∀ u v, E.l (d u v) = E.toAction.one c u v) (u v w : Δ) :
    E.toAction.two d u v w = 0 := by
  apply E.mono
  simp only [Action.two,map_add,map_sub,←E.left,h]
  exact E.toAction.boundary _ _ _ _

theorem solve (x : M) (p : E.extendsAt x) : ∃ a : Arrow E, a.a = x := by
  choose b c h using p
  have q (u v : Δ) := E.regular _ _ (E.nextPair h u v)
  choose d t r using q
  exact ⟨⟨x,b,c,d,h,t,r,E.final r⟩,rfl⟩

theorem criterion (x : M) : (∃ a : Arrow E, a.a = x) ↔ E.extendsAt x := by
  refine ⟨?_,E.solve x⟩
  rintro ⟨a,rfl⟩ u
  exact ⟨_,_,a.one u⟩

def nonzero (x : M) := ¬∃ b c, E.l b+E.r c=x

theorem nonempty (x : M) (p : E.extendsAt x) (t : E.nonzero x) :
    ∃ a : Arrow E, a.a=x ∧ E.nonzero a.a := by
  obtain ⟨a,rfl⟩ := E.solve x p
  exact ⟨a,rfl,t⟩

end Pair

end
end KSUnary