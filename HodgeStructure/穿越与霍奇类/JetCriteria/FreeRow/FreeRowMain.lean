import FreeRowProject

noncomputable section
namespace FreeRow
namespace Table

variable {U V H A R O : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup H]
    [AddCommGroup A] [AddCommGroup R] [AddCommGroup O]
    (t : Table U V H A R O)

open Polynomial

variable {t} {f : Face t} {W P : Type*} [AddCommGroup W] [AddCommGroup P]
    (e : Edges f W P) {K : Type*} [CommRing K] (p : Project f K)

def source : K →+ O := (t.send.comp p.chart).comp C.toAddMonoidHom

include e in
theorem read (z w : K[X]) :
    t.send (p.chart z) = t.send (p.chart w) ↔ z.eval (-p.a) = w.eval (-p.a) := by
  rw [same e, ← map_sub, read_zero, eval_sub, sub_eq_zero]

include e in
theorem translate (z : K[X]) :
    t.send (p.chart z) = source p (z.eval (-p.a)) := by
  change _ = t.send (p.chart (C (z.eval (-p.a))))
  exact (read e p _ _).mpr (by rw [eval_C])

include e in
theorem total : Function.Bijective (source p) := by
  constructor
  · intro a b hab
    have h := (read e p (C a) (C b)).mp hab
    simpa using h
  · intro b
    obtain ⟨a,rfl⟩ := sendOnto f b
    obtain ⟨z,rfl⟩ := p.covers a
    exact ⟨_, (translate e p z).symm⟩

def lift (edge : Edges f W P) : K ≃+ O :=
  AddEquiv.ofBijective (source p) (total edge p)

include e in
theorem recover (z : K[X]) :
    (lift p e).symm (t.send (p.chart z)) = z.eval (-p.a) := by
  apply (lift p e).injective
  rw [AddEquiv.apply_symm_apply]
  exact translate e p z

include e in
theorem recoverClosed (y : V) (z : K[X]) (hz : p.chart z = t.back y) :
    (lift p e).symm (t.res y) = z.eval (-p.a) := by
  rw [← openBack f, ← hz]
  exact recover e p z

include e in
theorem detect (b : O) (z : K[X]) :
    t.send (p.chart z) = b ↔ z.eval (-p.a) = (lift p e).symm b := by
  rw [← recover e p z]
  exact ((lift p e).symm.injective.eq_iff).symm

end Table
end FreeRow
