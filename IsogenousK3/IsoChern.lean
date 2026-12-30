import IsoChernBetti

noncomputable section
namespace IsoChern.Space

variable {I K B : Type*} [CommRing K] [CommRing B] [Algebra ℚ B]
  {S : Space K B} {m : ℤ}

def reg (e : I → S.Eval) (u : B) : I → ℚ := fun i => (e i).read u

namespace Pair
variable (P : S.Pair m)

def F20 (e : S.Eval) := Triple.x (e.ev (S.ch 1 P.F))
def F22 (e : S.Eval) := Triple.xz (e.ev (S.ch 2 P.F))
def G20 (e : S.Eval) := Triple.y (e.ev (S.ch 1 P.G))
def G22 (e : S.Eval) := Triple.yz (e.ev (S.ch 2 P.G))

/-- The 222 coefficient of the ordinary object. The sign comes from the
odd Chern component of the second dualized factor. -/
theorem cubic (pic : S.Picard) (hm : m ≠ 0) (e : S.Eval) :
    (m : ℚ)^2 * e.read (S.ch 3 P.x) =
      P.F22 e * (-P.G20 e) + P.F20 e * P.G22 e := by
  obtain ⟨_,_,_,hc⟩ := P.coefficients hm
  rw [P.delta]
  change (m : ℚ)^2 * e.read (S.ch 3 P.X₁₂ - S.r (S.ch 3 P.X₁₂)) = _
  rw [map_sub, e.last_zero, sub_zero, ← e.scalar, hc, mul_neg, map_add, map_neg, U, V,
    e.product, e.product, e.first_yz_zero pic, e.first_xz_zero pic, mul_zero, zero_mul,
    add_zero, zero_add, ← mul_neg]
  rfl

structure Factors (P : S.Pair m) (s d : ℤ) (j : Bool) (w : Cross.Series I)
    (q : I → ℚ) (e : I → S.Eval) : Prop where
  rk : (m : ℚ) = Cross.point s d j
  left : ∀ i, P.F20 (e i) = Cross.point s d j * Cross.low s d j (w.l i)
  right : ∀ i, P.G20 (e i) = Cross.point s d j * Cross.low s d j (w.m i)
  mixedL : ∀ i, P.F22 (e i) = Cross.ordinary s d j (w.l i) (w.n i) (q i)
  mixedR : ∀ i, P.G22 (e i) = Cross.ordinary s d j (w.m i) (w.n i) (q i)

variable {s d : ℤ} {j : Bool} {w : Cross.Series I} {q : I → ℚ} {e : I → S.Eval}

theorem Factors.nonzero {P : S.Pair m} (f : P.Factors s d j w q e)
    (hs : s ≠ 0) : m ≠ 0 := by
  intro h
  apply Cross.point_ne hs d j
  rw [← f.rk, h, Int.cast_zero, zero_pow (by decide : 2 ≠ 0)]

theorem measure (pic : S.Picard) (hs : s ≠ 0) (f : P.Factors s d j w q e) (i : I) :
    Cross.point s d j ^ 2 * reg e (S.ch 3 P.x) i =
      Cross.measure s d j (w.l i) (w.m i) (w.n i) (q i) := by
  have h := P.cubic pic (f.nonzero hs) (e i)
  rw [f.rk, f.left, f.right, f.mixedL, f.mixedR] at h
  exact h

theorem values (pic : S.Picard) (hs : s ≠ 0) (f : P.Factors s d j w q e) :
    reg e (S.ch 3 P.x) = Cross.values s d w := by
  funext i
  exact Cross.recover_ordinary hs j _ _ _ _ _ (P.measure pic hs f i)

end Pair
end IsoChern.Space
