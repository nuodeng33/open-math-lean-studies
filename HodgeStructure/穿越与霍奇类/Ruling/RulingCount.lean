import RulingWitness

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} {G : Type*} [AddCommGroup G] (c : DoubleCover G)

abbrev Good (I : Type*) (c : DoubleCover G) :=
  {d : Blocks I c → G // Function.Bijective (order c d)}

def orbit (d : Good I c) (i : I) : Equiv.Perm (EvenSide c) where
  toFun x := ((label c).symm (d.1 (i,x))).1
  invFun y := ((Equiv.ofBijective _ d.2).symm (i,y)).2
  left_inv x := by
    have h := (Equiv.ofBijective _ d.2).symm_apply_apply (i,x)
    exact congrArg Prod.snd h
  right_inv y := by
    let e := Equiv.ofBijective _ d.2
    have h : order c d.1 (e.symm (i,y)) = (i,y) := e.apply_symm_apply (i,y)
    have hx : (e.symm (i,y)).1 = i := congrArg Prod.fst h
    have hl : (i,(e.symm (i,y)).2) = e.symm (i,y) := Prod.ext hx.symm rfl
    change (order c d.1 (i,(e.symm (i,y)).2)).2 = y
    rw [hl,h]

def writeShift (p : (I → Equiv.Perm (EvenSide c)) × (Blocks I c → Bool)) : Good I c := by
  let f := fun x : Blocks I c => label c (p.1 x.1 x.2,p.2 x)
  refine ⟨f, ?_⟩
  have h : order c f = Equiv.prodCongrRight p.1 := by
    funext x
    simp [order,f]
    rfl
  rw [h]
  exact (Equiv.prodCongrRight p.1).bijective

def coding (I : Type*) (c : DoubleCover G) :
    Good I c ≃ (I → Equiv.Perm (EvenSide c)) × (Blocks I c → Bool) where
  toFun d := (orbit c d,fun x => ((label c).symm (d.1 x)).2)
  invFun := writeShift c
  left_inv d := by
    apply Subtype.ext
    funext x
    exact (label c).apply_symm_apply (d.1 x)
  right_inv p := by
    apply Prod.ext
    · funext i
      apply Equiv.ext
      intro x
      simp [orbit,writeShift]
    · funext i
      simp [writeShift]


variable [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

theorem count :
    traceTable I c (marker I c) =
      ((Nat.factorial (Fintype.card (EvenSide c)) : ℤ) ^ Fintype.card I) *
        2 ^ (Fintype.card I * Fintype.card (EvenSide c)) := by
  let D := fun d : Blocks I c → G => Function.Bijective (order c d)
  have hc := Fintype.card_congr (coding I c)
  have he : traceTable I c (marker I c) =
      ∑ d, if D d then (1 : ℤ) else 0 := by
    exact sum_congr rfl fun d _ => term c d
  rw [he,sum_boole, ← Fintype.card_subtype]
  change (Fintype.card (Good I c) : ℤ) = _
  rw [hc,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_perm,
    Fintype.card_bool,Fintype.card_prod]
  push_cast
  rfl

end
end RulingTrace
