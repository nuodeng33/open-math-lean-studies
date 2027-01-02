import NodeGysinPair

noncomputable section
open PowerSeries
namespace NodeGysin

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Data on P(V). The two terms of the excess formula are given separately. -/
structure Geometry (M : Bundle R S) (H : M.Flag) (N : Bundle R T) where
  vSeg : N.seg = H.segV
  vUnit : coeff 0 N.seg = 1
  span : N.Spans
  plane : T
  excess : N.push plane = M.push (top M.ξ (H.r + M.d) H.U)
  primitive : (2 * plane - N.ξ ^ (H.r + N.d)) * N.ξ = 0

namespace Geometry
variable {M : Bundle R S} {H : M.Flag} {N : Bundle R T}
  (g : Geometry M H N)

def delta : T := 2 * g.plane - N.ξ ^ (H.r + N.d)

theorem pushed : N.push g.delta = H.exceptional := by
  unfold delta Bundle.Flag.exceptional
  rw [two_mul, map_sub, map_add, g.excess, N.upper, g.vSeg, two_mul]

theorem formula : N.push g.delta = (-1 : R) ^ (H.r + M.d) * coeff H.r H.cR :=
  g.pushed.trans H.signed_top

theorem betti : g.delta = 0 ↔ coeff H.r H.cR = 0 := by
  rw [← H.exact_read, ← g.pushed]
  exact ⟨fun h => by rw [h, map_zero], N.kill g.delta g.span g.vUnit g.primitive⟩

theorem tests {Z : Type*} (f : R → Z) :
    Set.range (fun z : T => f (N.push (z * g.delta))) =
      Set.range (fun z : R => f (z * coeff H.r H.cR)) := by
  rw [N.products f g.delta g.span g.primitive, g.formula]
  ext k
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z * (-1 : R) ^ (H.r + M.d), congrArg f (mul_assoc _ _ _)⟩
  · rintro ⟨z,rfl⟩
    refine ⟨z * (-1 : R) ^ (H.r + M.d), ?_⟩
    have sq : (-1 : R) ^ (H.r + M.d) * (-1 : R) ^ (H.r + M.d) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    dsimp only
    rw [← mul_assoc, mul_assoc z, sq, mul_one]

theorem numerical {Z : Type*} [Zero Z] (f : R → Z) :
    (∀ z : T, f (N.push (z * g.delta)) = 0) ↔
    ∀ z : R, f (z * coeff H.r H.cR) = 0 := by
  constructor
  · intro h z
    have hx : f (z * coeff H.r H.cR) ∈
        Set.range (fun z : R => f (z * coeff H.r H.cR)) := ⟨z,rfl⟩
    rw [← g.tests f] at hx
    obtain ⟨u,hu⟩ := hx
    exact hu.symm.trans (h u)
  · intro h z
    have hx : f (N.push (z * g.delta)) ∈
        Set.range (fun z : T => f (N.push (z * g.delta))) := ⟨z,rfl⟩
    rw [g.tests f] at hx
    obtain ⟨u,hu⟩ := hx
    exact hu.symm.trans (h u)

end Geometry
end NodeGysin
