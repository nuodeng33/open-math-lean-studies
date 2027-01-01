import GermJordan

open PowerSeries
namespace Germ
namespace Chart

variable {K : Type*} [Field K] [CharZero K] (A B : Chart K)

structure Link (x y : K⟦X⟧) (b c : ℕ) where
  J : Jord K b c
  v : ℕ → K⟦X⟧
  head : v 0 = 1
  source : ∀ i, (Jord.cubic (J.apply v)).logTerm i =
      (exponent i : K⟦X⟧) * ((A.series i).subst x : K⟦X⟧)
  target : ∀ i, (Jord.cubic v).logTerm i =
      (exponent i : K⟦X⟧) * ((B.series i).subst y : K⟦X⟧)
  xb : constantCoeff x = 0
  yc : constantCoeff y = 0
  xo : x.order = b
  yo : y.order = c
  bp : b ≠ 0
  cp : c ≠ 0

namespace Link
variable {A B} {x y : K⟦X⟧} {b c : ℕ} (H : A.Link B x y b c)

include H
theorem link_pull : A.Pull B x y b c :=
  Terms.toPull
    ⟨Jord.cubic (H.J.apply H.v), Jord.cubic H.v, H.J.start,
     H.J.normal H.v H.head,H.source,H.target,H.xb,H.yc,H.xo,H.yo,H.bp,H.cp⟩

/-- In the entire pair of systems the same invertible formal graph
    describes all local branches, with equal projection orders. -/
theorem universal :
    b = c ∧ constantCoeff (A.graph B) = 0 ∧ IsUnit (coeff 1 (A.graph B)) ∧
    ∃ g : K⟦X⟧, constantCoeff g = 0 ∧
        g.subst (A.graph B) = X ∧ (A.graph B).subst g = X ∧
        ∀ x' y' : K⟦X⟧, ∀ b' c' : ℕ, A.Link B x' y' b' c' →
           b' = c' ∧ x' = (A.graph B).subst y' ∧ y' = g.subst x' := by
  obtain ⟨h,u,g,h0,h1,h2,hg⟩ := H.link_pull.single
  refine ⟨h,A.graph_zero B,u,g,h0,h1,h2,?_⟩
  exact fun x' y' b' c' D => hg x' y' b' c' D.link_pull

end Link
end Chart
end Germ
