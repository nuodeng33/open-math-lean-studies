import FibreKernel

namespace FibreIntegral
open FibreKernel

variable {A B M C : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup M] [AddCommGroup C] {t : M →+ M}

structure Base (p : Lift A M t) (C : Type*) [AddCommGroup C] where
  down : A →+ C
  lift : C →+ A
  degree : ∀ z, down (lift z) = (2 : ℕ) • z
  branches : ∀ x, lift (down x) = p.posPart x
  mapsDown : ∀ x, down (p.deck x) = down x
  mapsUp : ∀ z, p.deck (lift z) = lift z

variable {p : Lift A M t} {q : Lift B M t} (i : Base p C) (j : Base q C)

def pass (m : ℕ) (x : A) :=
  (p.arrow q) (p.negPart x) + m • j.lift (i.down x)

theorem reduces (x : A) : i.down (p.negPart x) = 0 := by
  simp only [Lift.negPart, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
    map_sub, i.mapsDown, sub_self]

theorem rises (z : C) : p.negPart (i.lift z) = 0 := by
  simp only [Lift.negPart, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
    i.mapsUp, sub_self]

theorem vanish (x : A) : j.down ((p.arrow q) (p.negPart x)) = 0 := by
  rw [p.inter, reduces]

theorem negative (x : A) (m : ℕ) :
    q.negPart (pass i j m x) = (2 : ℕ) • (p.arrow q) (p.negPart x) := by
  rw [pass,map_add,map_nsmul,rises,smul_zero,add_zero,←p.inter,p.twice,map_nsmul]

theorem positive (x : A) (m n : ℕ) (h : n*m = 2) :
    n • i.lift (j.down (pass i j m x)) = (4 : ℕ) • p.posPart x := by
  rw [pass,map_add,vanish j,map_nsmul,j.degree,zero_add,map_nsmul,
    map_nsmul,i.branches,←mul_smul,h,←mul_smul]
  rfl

theorem integral (cross : ∀ z, q.fibre (p.fibre z) = t (p.fibre (q.fibre z)))
    (m n : ℕ) (h : n*m = 2) (x : A) :
    pass j i n (pass i j m x) = (8 : ℕ) • x := by
  rw [pass,negative,positive i j x m n h,map_nsmul,p.transfer q cross,
    ←mul_smul,show 2*2=4 by rfl,←smul_add,p.split,←mul_smul]
  rfl

theorem both (ct : ∀ y, t (t y) = y)
    (cross : ∀ z, q.fibre (p.fibre z) = t (p.fibre (q.fibre z))) :
    (∀ x, pass j i 2 (pass i j 1 x) = (8 : ℕ) • x) ∧
    (∀ y, pass i j 1 (pass j i 2 y) = (8 : ℕ) • y) := by
  have rev (z : M) : p.fibre (q.fibre z) = t (q.fibre (p.fibre z)) := by
    rw [cross,ct]
  exact ⟨integral i j cross 1 2 rfl, integral j i rev 2 1 rfl⟩

end FibreIntegral