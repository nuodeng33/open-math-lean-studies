import IsoChernCoeffs

/-! Point specializations on ordinary K-theory and the rational Chow ring.
The first two differences can be taken in the integral ring, before
applying the ordinary Chern character or inverting the rank. -/

noncomputable section
namespace IsoChern
variable {K B : Type*} [CommRing K] [CommRing B] [Algebra ℚ B]

structure Space (K B : Type*) [CommRing K] [CommRing B] [Algebra ℚ B] where
  total : K →+* PowerSeries B
  dual : K →+* K
  rank : K →+* ℤ
  ch_rank : ∀ y, component total 0 y = (rank y : B)
  sign : ∀ n y, component total n (dual y) = (-1)^n * component total n y
  a : K →+* K
  b : K →+* K
  c : K →+* K
  p : B →ₐ[ℚ] B
  q : B →ₐ[ℚ] B
  r : B →ₐ[ℚ] B
  pq : Function.Commute p q
  pr : Function.Commute p r
  qr : Function.Commute q r
  fa : ∀ n y, component total n (a y) = p (component total n y)
  fb : ∀ n y, component total n (b y) = q (component total n y)
  fc : ∀ n y, component total n (c y) = r (component total n y)
  a_dual : Function.Commute a dual
  b_dual : Function.Commute b dual
  ab : Function.Commute a b

namespace Space
variable (S : Space K B)
abbrev ch := component S.total

/-- Picard splitting stated only for the image of the ordinary first Chern class. -/
def Picard : Prop :=
  ∀ y : K, ∃ u v w : B, S.ch 1 y = u + v + w ∧ S.q u = u ∧ S.r u = u ∧
    S.p v = v ∧ S.r v = v ∧ S.p w = w ∧ S.q w = w

structure Pair (S : Space K B) (m : ℤ) where
  E : K
  F : K
  G : K
  H : K
  identity : E * H = F * S.dual G
  self : S.dual H = H
  rank : S.rank H = m ^ 2
  bF : S.b F = F
  aG : S.a G = G
  aH : S.a H = H
  bH : S.b H = H

theorem Picard.left {S : Space K B} (pic : Picard S) (y : K) :
    S.r (S.ch 1 (y - S.a y)) = S.ch 1 (y - S.a y) := by
  obtain ⟨u,v,w,e,_,ru,pv,_,pw,_⟩ := pic y
  rw [map_sub, S.fa, e, map_add, map_add, pv, pw, map_sub, map_add,
    map_add, ru, map_add, map_add, ← S.pr u, ru]
  abel

theorem Picard.right {S : Space K B} (pic : Picard S) (y : K) :
    S.r (S.ch 1 (y - S.b y)) = S.ch 1 (y - S.b y) := by
  obtain ⟨u,v,w,e,qu,_,_,rv,_,qw⟩ := pic y
  rw [map_sub, S.fb, e, map_add, map_add, qu, qw, map_sub, map_add,
    map_add, rv, map_add, map_add, ← S.qr v, rv]
  abel

namespace Pair
variable {S : Space K B} {m : ℤ} (P : S.Pair m)

def U := P.F - S.a P.F
def V := P.G - S.b P.G
def X₁₂ := Cross.step S.a.toAddMonoidHom (Cross.step S.b.toAddMonoidHom P.E)
def x := Cross.delta S.a.toAddMonoidHom S.b.toAddMonoidHom S.c.toAddMonoidHom P.E

theorem anchored : P.X₁₂ * P.H = P.U * S.dual P.V := by
  have b : (P.E - S.b P.E) * P.H = P.F * S.dual P.V := by
    have hb := congrArg S.b P.identity
    rw [map_mul, P.bH, map_mul, P.bF, S.b_dual P.G] at hb
    rw [sub_mul, P.identity, hb, V, map_sub, mul_sub]
  have ha := congrArg S.a b
  have av : S.a (S.dual P.V) = S.dual P.V := by
    rw [S.a_dual P.V, V, map_sub S.a, P.aG, S.ab P.G, P.aG]
  rw [map_mul, P.aH, map_mul, av] at ha
  change ((P.E - S.b P.E) - S.a (P.E - S.b P.E)) * P.H = _
  rw [sub_mul, b, ha, U, sub_mul]

theorem rankU : S.ch 0 P.U = 0 := by
  rw [U, map_sub, S.fa, S.ch_rank, map_intCast, sub_self]

theorem rankV : S.ch 0 P.V = 0 := by
  rw [V, map_sub, S.fb, S.ch_rank, map_intCast, sub_self]

theorem rankH : S.ch 0 P.H = algebraMap ℚ B ((m : ℚ)^2) := by
  rw [S.ch_rank, P.rank, Int.cast_pow, map_pow, map_intCast]

theorem coefficients (hm : m ≠ 0) :
    S.ch 0 P.X₁₂ = 0 ∧ S.ch 1 P.X₁₂ = 0 ∧
    S.ch 2 P.X₁₂ = S.ch 1 P.U * (-S.ch 1 P.V) * algebraMap ℚ B ((m : ℚ)^2)⁻¹ ∧
    S.ch 3 P.X₁₂ * algebraMap ℚ B ((m : ℚ)^2) =
      S.ch 2 P.U * (-S.ch 1 P.V) + S.ch 1 P.U * S.ch 2 P.V := by
  exact anchored_coefficients S.total S.dual S.sign (pow_ne_zero 2 (Int.cast_ne_zero.mpr hm))
    P.anchored P.self P.rankH P.rankU P.rankV

theorem delta (n : ℕ) :
    S.ch n P.x = Cross.step S.r.toAddMonoidHom (S.ch n P.X₁₂) := by
  have ha : S.ch n P.X₁₂ = Cross.step S.p.toAddMonoidHom
      (Cross.step S.q.toAddMonoidHom (S.ch n P.E)) := by
    change S.ch n ((P.E - S.b P.E) - S.a (P.E - S.b P.E)) =
      S.ch n P.E - S.q (S.ch n P.E) - S.p (S.ch n P.E - S.q (S.ch n P.E))
    rw [map_sub, S.fa, map_sub, S.fb]
  rw [ha, x, Cross.delta_map _ _ _ S.p.toAddMonoidHom S.q.toAddMonoidHom
    S.r.toAddMonoidHom (S.ch n) (S.fa n) (S.fb n) (S.fc n), Cross.delta,
    Cross.step_comm S.q.toAddMonoidHom S.r.toAddMonoidHom S.qr,
    Cross.step_comm S.p.toAddMonoidHom S.r.toAddMonoidHom S.pr]

theorem low (pic : S.Picard) (hm : m ≠ 0) : ∀ n < 3, S.ch n P.x = 0 := by
  obtain ⟨e0,e1,e2,_⟩ := P.coefficients hm
  intro n hn
  rw [P.delta]
  apply Cross.step_fixed
  change S.r (S.ch n P.X₁₂) = _
  match n with
  | 0 => rw [e0, map_zero]
  | 1 => rw [e1, map_zero]
  | 2 =>
    rw [e2, map_mul, map_mul, map_neg, U, V, pic.left, pic.right, AlgHom.commutes]
  | _+3 => omega

end Pair
end Space
end IsoChern
