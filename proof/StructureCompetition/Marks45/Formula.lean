module

public import StructureCompetition.Marks45.Symbols

/-!
# Finite signed sums and products in the two formal generators

NIL-SECANT-44-CHECK.md §§1,7. Each scalar coefficient is an actual
polynomial in forty-three real coordinates. Weight four is assigned
to the quartic and weight one to the scaled linear variable.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

inductive Formula where
  | scalar (p : Symbol)
  | quart
  | lin
  | sum (p q : Formula)
  | product (p q : Formula)

instance : Add Formula := ⟨Formula.sum⟩
instance : Mul Formula := ⟨Formula.product⟩
instance : Sub Formula := ⟨fun p q => p + Formula.scalar (-1) * q⟩

def Formula.limit : Formula → ℕ
  | scalar _ => 0
  | quart => 4
  | lin => 1
  | sum p q => max p.limit q.limit
  | product p q => p.limit + q.limit

def Formula.apply (t U : ℝ[X]) (s : TableEntries) (z : Chart) : Formula → ℝ[X]
  | scalar p => C (specialize s z p)
  | quart => t
  | lin => U
  | sum p q => apply t U s z p+apply t U s z q
  | product p q => apply t U s z p*apply t U s z q

def twice (p : Formula) := p*p
def thrice (p : Formula) := p*p*p

theorem Formula.add_apply (t U : ℝ[X]) (s : TableEntries) (z : Chart) (p q : Formula) :
    (p+q).apply t U s z = p.apply t U s z+q.apply t U s z := rfl

theorem Formula.mul_apply (t U : ℝ[X]) (s : TableEntries) (z : Chart) (p q : Formula) :
    (p*q).apply t U s z = p.apply t U s z*q.apply t U s z := rfl

theorem Formula.sub_apply (t U : ℝ[X]) (s : TableEntries) (z : Chart) (p q : Formula) :
    (p-q).apply t U s z = p.apply t U s z-q.apply t U s z := by
  change p.apply t U s z + C (specialize s z (-1))*q.apply t U s z = _
  rw [map_neg,map_one,map_neg,map_one,neg_one_mul,sub_eq_add_neg]

theorem twice_apply (t U : ℝ[X]) (s : TableEntries) (z : Chart) (p : Formula) :
    (twice p).apply t U s z = (p.apply t U s z)^2 := (pow_two _).symm

theorem thrice_apply (t U : ℝ[X]) (s : TableEntries) (z : Chart) (p : Formula) :
    (thrice p).apply t U s z = (p.apply t U s z)^3 := by
  rw [thrice,Formula.mul_apply,Formula.mul_apply,pow_succ,pow_two]

structure Term where
  i : ℕ
  j : ℕ
  scalar : Symbol

def Term.times (a b : Term) : Term :=
  ⟨a.i+b.i,a.j+b.j,a.scalar*b.scalar⟩

def Term.weight (a : Term) := 4*a.i+a.j

def Formula.terms : Formula → List Term
  | scalar p => [⟨0,0,p⟩]
  | quart => [⟨1,0,1⟩]
  | lin => [⟨0,1,1⟩]
  | sum p q => p.terms ++ q.terms
  | product p q => p.terms.flatMap fun a => q.terms.map a.times

end
end StructureCompetition.Marks45
