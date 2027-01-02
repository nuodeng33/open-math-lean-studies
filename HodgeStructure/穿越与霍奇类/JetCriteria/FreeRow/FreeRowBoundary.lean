import FreeRowCayley

namespace FreeRow
namespace Table

variable {U V H A R O : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup H]
    [AddCommGroup A] [AddCommGroup R] [AddCommGroup O]
    (t : Table U V H A R O)

/-- Geometry of one coordinate face. In the intended realization, l=m-1,
    the first moment is (1/2)^l times the pushforward from S into P^N. -/
structure Face where
  h : U →+ U
  x : A →+ A
  trace : U →+ R
  pt : R →+ U
  tr_pt : ∀ r, trace (pt r) = r
  pt_zero : ∀ r, h (pt r) = 0
  double : ∀ a : U, ∃ b : U, b + b = a
  root : U → H
  edge : ∀ a, t.res (t.qv (root a)) = 0
  push : ∀ a, t.qu (root a) = h a + h a
  cut : ∀ a, t.coeff (root a) t.l = 0
  lower : ∀ a i, 0 < i → i < t.l → moment x (t.coeff (root a)) i = 0
  top : ∀ a, (2^t.l : ℕ) • t.head (moment x (t.coeff (root a)) 0) = trace a

variable {t} (f : Face t)

theorem edgeFormula (a : U) :
    t.send (f.h a + f.h a) +
      t.res (t.emit 0 (t.head (moment f.x (t.coeff (f.root a)) 0))) = 0 := by
  have hz := first_coeff f.x _ _ t.pos (f.cut a) (f.lower a)
  have h := t.oneColumn (f.root a)
  rwa [f.edge, f.push, hz, eq_comm] at h

include f in
theorem killOrdinary (r : R) : t.res (t.emit 0 r) = 0 := by
  have h := edgeFormula f (f.pt r)
  rw [f.pt_zero, zero_add, map_zero, zero_add] at h
  calc
    _ = t.res (t.emit 0 (f.trace (f.pt r))) := by rw [f.tr_pt]
    _ = 0 := by rw [← f.top, map_nsmul, map_nsmul, h, nsmul_zero]

theorem killCup (a : U) : t.send (f.h a) = 0 := by
  obtain ⟨b, rfl⟩ := f.double a
  have e := edgeFormula f b
  rw [killOrdinary f, add_zero] at e
  rw [map_add f.h, e]

include f in
theorem openBack (b : V) : t.send (t.back b) = t.res b := by
  have e := t.oneColumn (t.v b)
  rw [t.vn, killOrdinary f, add_zero] at e
  exact e.symm

include f in
theorem sendOnto : Function.Surjective t.send := by
  intro a
  obtain ⟨b,rfl⟩ := t.onto a
  exact ⟨_, openBack f b⟩

end Table
end FreeRow
