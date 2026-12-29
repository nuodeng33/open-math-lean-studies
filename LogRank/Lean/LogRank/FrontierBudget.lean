module

public import LogRank.FrontierRefusal
public import LogRank.EvasiveWitness
public import LogRank.CondenseLinear

/-! The depth condition is passed to lists, including repetitions, once the original sides are long enough. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable {f : X → Y → Bool}

def Savings (f : X → Y → Bool) (n : ℕ) :=
  ∀ (x : Fin (2^n) → X) (y : Fin (2^n) → Y), Computes (fun i j => f (x i) (y j)) n

theorem Savings.pull (hs : Savings f n) (l : I → X) (e : J → Y) :
    Savings (fun i j => f (l i) (e j)) n := fun x y => hs (l ∘ x) (e ∘ y)

theorem Savings.flip (hs : Savings f n) :
    Savings (Function.swap f) n := fun x y => (hs y x).swap

theorem Savings.avoid (hs : Savings f n) : Evasive.Avoid f n :=
  fun x y => (hs x y).cost_le

theorem Savings.small [Fintype X] [Fintype Y] (hs : Savings f n) (hn : 0 < n) :
    2*(commMatrix f).rank ≤ 2^n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_contra! hh
  rw [pow_succ] at hh
  have hp := Nat.two_pow_pos n
  obtain ⟨a,e,he⟩ := Evasive.minor (f := f) (k := 2^n+1) (by omega)
  let i := Fin.castLEEmb (show 2^n+1 ≤ 2^(n+1) by rw [pow_succ];omega)
  let v := Function.invFun i
  have hi : Function.LeftInverse v i := Function.leftInverse_invFun i.injective
  have ht := (hs (a ∘ v) (e ∘ v)).pullInputs i i
  simp only [Function.comp_apply,hi _] at ht
  have hu := Evasive.total ht
  have hv := Evasive.rank_twice (fun i j => f (a i) (e j))
  rw [he] at hv
  rw [pow_succ] at hu
  omega

theorem of_avoid [Fintype X] [Fintype Y] (ha : Evasive.Avoid f n)
    (hd : n+1 < detCommComplexity f) : Savings f n := by
  obtain ⟨hx,hy⟩ := Condense.dimensions hd
  intro x y
  obtain ⟨a,l,hl⟩ := Condense.pad x hx
  obtain ⟨e,p,hp⟩ := Condense.pad y hy
  have h := ((computes_iff _).mpr (ha a e)).pullInputs l p
  simpa only [hl,hp] using h

end LogRank.Frontier
