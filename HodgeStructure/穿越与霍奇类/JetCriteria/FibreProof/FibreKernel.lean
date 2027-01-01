import Mathlib.Algebra.Module.LinearMap.Basic

namespace FibreKernel

variable {A B M : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]

structure Lift (A M : Type*) [AddCommGroup A] [AddCommGroup M]
    (t : M →+ M) where
  up : A →+ M
  dn : M →+ A
  fibre : M →+ M
  deck : A →+ A
  ups : ∀ z, up (dn z) = z + fibre z
  dns : ∀ z, dn (up z) = (2 : ℕ) • z
  left : ∀ z, fibre (up z) = up z
  right : ∀ z, dn (fibre z) = dn z
  central : ∀ z, t (fibre z) = fibre (t z)
  involution : ∀ z, deck (deck z) = z
  equivUp : ∀ z, up (deck z) = t (up z)
  equivDn : ∀ z, dn (t z) = deck (dn z)

namespace Lift

variable {t : M →+ M} (p : Lift A M t) (q : Lift B M t)

def negPart : A →+ A := AddMonoidHom.id A - p.deck
def posPart : A →+ A := AddMonoidHom.id A + p.deck
def arrow : A →+ B := q.dn.comp p.up

theorem split (x : A) : p.negPart x + p.posPart x = (2 : ℕ) • x := by
  simp only [negPart,posPart,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,
    AddMonoidHom.id_apply,two_nsmul]
  exact sub_add_add_cancel _ _ _

theorem twice (x : A) : p.negPart (p.negPart x) = (2 : ℕ) • p.negPart x := by
  simp only [negPart,AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
    map_sub,p.involution,two_nsmul]
  rw [←neg_sub x (p.deck x), sub_neg_eq_add]

theorem inter (x : A) :
    (p.arrow q) (p.negPart x) = q.negPart ((p.arrow q) x) := by
  simp only [negPart,arrow,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,
    AddMonoidHom.comp_apply,map_sub,p.equivUp,q.equivDn]

theorem cancel (cross : ∀ z, q.fibre (p.fibre z) = t (p.fibre (q.fibre z)))
    (x : A) : p.dn (q.fibre (p.up (p.negPart x))) = 0 := by
  have h : q.fibre (p.up x) = t (p.fibre (q.fibre (p.up x))) := by
    simpa only [p.left] using cross (p.up x)
  have eq : p.dn (q.fibre (p.up x)) = p.dn (q.fibre (p.up (p.deck x))) := by
    calc
      _ = p.dn (t (p.fibre (q.fibre (p.up x)))) := congrArg p.dn h
      _ = _ := by rw [p.central,p.right,p.equivUp,q.central]
  simp only [negPart,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,map_sub]
  exact sub_eq_zero.mpr eq

theorem transfer (cross : ∀ z, q.fibre (p.fibre z) = t (p.fibre (q.fibre z)))
    (x : A) : (q.arrow p) ((p.arrow q) (p.negPart x)) = (2 : ℕ) • p.negPart x := by
  simp only [arrow, AddMonoidHom.comp_apply, q.ups,map_add,p.dns,p.cancel q cross,add_zero]

end Lift
end FibreKernel