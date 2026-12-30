import IsoChern

/-! Recover the exact hypotheses of the earlier Trident synthesis.
The third jet includes the true degree-two correction to the reciprocal
of the auxiliary endomorphism character. -/
noncomputable section
namespace IsoChern.Space
variable {K B : Type*} [CommRing K] [CommRing B] [Algebra ℚ B]
  {I : Type*} {C : ℕ → Type*} [∀ i, Zero (C i)]
  (S : Space K B)

def cuts (L : Cross.Layers K B C) (eq : ∀ n u, S.ch n u = L.ch n u) :
    Cross.Cuts L where
  a := S.a.toAddMonoidHom
  b := S.b.toAddMonoidHom
  c := S.c.toAddMonoidHom
  p := S.p.toAddMonoidHom
  q := S.q.toAddMonoidHom
  r := S.r.toAddMonoidHom
  pq := S.pq
  pr := S.pr
  qr := S.qr
  add := S.ch
  match_ch := eq
  fa := S.fa
  fb := S.fb
  fc := S.fc

def jet (u : K) : Cross.Jet B := Cross.part (fun n => S.ch n u)

namespace Pair
variable {S : Space K B} {m : ℤ} (P : S.Pair m)

def invH : Cross.Jet B :=
  let c := algebraMap ℚ B ((m : ℚ)^2)⁻¹
  ⟨c, 0, -S.ch 2 P.H * c * c⟩

theorem invH_correct (hm : m ≠ 0) :
    Cross.mult (S.jet P.H) P.invH = ⟨1,0,0⟩ := by
  have hx : S.ch 1 P.H = 0 := by
    apply self_neg_zero
    simpa only [P.self, pow_one, neg_one_mul] using S.sign 1 P.H
  have hr : algebraMap ℚ B ((m : ℚ)^2) * algebraMap ℚ B ((m : ℚ)^2)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 (Int.cast_ne_zero.mpr hm)), map_one]
  simp only [Cross.mult, jet, Cross.part, invH, P.rankH, hx, hr, mul_zero, zero_mul,
    add_zero, Cross.Jet.mk.injEq]
  refine ⟨trivial, trivial, ?_⟩
  rw [mul_left_comm, hr, mul_one]
  ring

def product (pic : S.Picard) (hm : m ≠ 0) :
    Cross.ProductData S.r.toAddMonoidHom (fun n => S.ch n P.X₁₂) where
  P := S.jet P.U
  Q := S.jet (S.dual P.V)
  H := P.invH
  fact := by
    obtain ⟨e0,e1,e2,_⟩ := P.coefficients hm
    simp only [jet, Cross.part, Cross.mult, invH, e0, e1, e2, P.rankU, ch, S.sign,
      P.rankV, mul_zero, zero_mul, zero_add, add_zero, pow_one, neg_one_mul]
  pr := P.rankU
  qr := by
    change S.ch 0 (S.dual P.V) = _
    rw [S.sign, P.rankV, mul_zero]
  p1 := pic.left P.F
  q1 := by
    change S.r (S.ch 1 (S.dual P.V)) = S.ch 1 (S.dual P.V)
    rw [S.sign, pow_one, neg_one_mul, map_neg, V, pic.right]
  const := S.r.commutes _
  mul := map_mul S.r

variable {L : Cross.Layers K B C} (eq : ∀ n u, S.ch n u = L.ch n u)

def T (pic : S.Picard) (hm : m ≠ 0) :
    Cross.ProductData (S.cuts L eq).r (fun n => L.ch n (Cross.anchored (S.cuts L eq) P.E)) := by
  have h : (fun n => L.ch n (Cross.anchored (S.cuts L eq) P.E)) =
      fun n => S.ch n P.X₁₂ := funext fun n => (eq n P.X₁₂).symm
  rw [h]
  exact P.product pic hm

theorem H_read {s d : ℤ} {j : Bool} {w : Cross.Series I}
    {q : I → ℚ} {e : I → S.Eval} (pic : S.Picard) (hs : s ≠ 0)
    (f : P.Factors s d j w q e) (i : I) :
    Cross.point s d j ^ 2 * reg e (Cross.delta (S.cuts L eq).p (S.cuts L eq).q
      (S.cuts L eq).r (L.ch 3 P.E)) i =
      Cross.measure s d j (w.l i) (w.m i) (w.n i) (q i) := by
  rw [← Cross.cut_ch, ← eq]
  exact P.measure pic hs f i

end Pair
end IsoChern.Space
