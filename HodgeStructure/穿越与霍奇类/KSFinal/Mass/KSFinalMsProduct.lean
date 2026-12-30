import KSFinalMsTopFixed

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

variable {m : ℕ}

def front (t : Index I (n+m)) : Index I n := fun a => t (Fin.castAdd m a)

def back (t : Index I (n+m)) : Index I m := fun a => t (Fin.natAdd n a)

def attach (x : Tensors I n) (y : Tensors I m) : Tensors I (n+m) :=
  fun t => x (front t) * y (back t)

omit [Fintype I] [DecidableEq I] in
theorem attach_nonzero (x : Tensors I n) (y : Tensors I m) (hx : x≠0) (hy : y≠0) :
    attach x y≠0 := by
  obtain ⟨s,hs⟩ := not_forall.mp (show ¬∀ s, x s=0 from fun he => hx (funext he))
  obtain ⟨t,ht⟩ := not_forall.mp (show ¬∀ t, y t=0 from fun he => hy (funext he))
  intro hz
  have he := congrFun hz (Fin.append s t)
  have hf : front (n:=n) (m:=m) (Fin.append s t)=s := funext (Fin.append_left s t)
  have hb : back (n:=n) (m:=m) (Fin.append s t)=t := funext (Fin.append_right s t)
  rw [attach,hf,hb,Pi.zero_apply] at he
  exact mul_ne_zero hs ht he

omit [Fintype I] [DecidableEq I] in
theorem left_right (a : Fin n) (b : Fin m) : Fin.castAdd m a≠Fin.natAdd n b := by
  intro h
  have he := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at he
  omega

omit [Fintype I] [DecidableEq I] in
theorem head_update (t : Index I (n+m)) (p : Fin n) (i : I) :
    front (n:=n) (m:=m) (Function.update t (Fin.castAdd m p) i)=
      Function.update (front t) p i ∧
    back (n:=n) (m:=m) (Function.update t (Fin.castAdd m p) i)=back t := by
  constructor
  · funext q
    by_cases h : q=p
    · subst q;simp [front]
    have he := (Fin.castAdd_injective n m).ne h
    rw [front,Function.update_of_ne he,Function.update_of_ne h]
    rfl
  funext q
  exact Function.update_of_ne (left_right p q).symm _ _

omit [Fintype I] [DecidableEq I] in
theorem tail_update (t : Index I (n+m)) (p : Fin m) (i : I) :
    front (n:=n) (m:=m) (Function.update t (Fin.natAdd n p) i)=front t ∧
    back (n:=n) (m:=m) (Function.update t (Fin.natAdd n p) i)=
      Function.update (back t) p i := by
  constructor
  · funext q
    exact Function.update_of_ne (left_right q p) _ _
  funext q
  by_cases h : q=p
  · subst q;simp [back]
  have he : Fin.natAdd n q≠Fin.natAdd n p := fun e =>
    h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  rw [back,Function.update_of_ne he,Function.update_of_ne h]
  rfl

omit [Fintype I] in
theorem occ_parts (t : Index I (n+m)) (i : I) :
    occurrences t i = occurrences (front (n:=n) (m:=m) t) i +
      occurrences (back (n:=n) (m:=m) t) i := by
  rw [← Int.ofNat_inj,Int.natCast_add,occ_delta,occ_delta,occ_delta,Fin.sum_univ_add]
  rfl

theorem attach_move (x : Tensors I n) (y : Tensors I m) (i j : I) :
    move i j (attach x y)=attach (move i j x) y + attach x (move i j y) := by
  funext t
  rw [move_sum,move_sum,move_sum,Finset.sum_apply,Fin.sum_univ_add,Pi.add_apply,
    attach,attach,Finset.sum_apply,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    rw [put,attach,(head_update t p j).1,(head_update t p j).2,put,ite_mul,zero_mul]
    rfl
  apply Finset.sum_congr rfl
  intro p _
  rw [put,attach,(tail_update t p j).1,(tail_update t p j).2,put,mul_ite,mul_zero]
  rfl

theorem attach_fixed (u : I→ℚ) (x : Tensors I n) (y : Tensors I m)
    (hx : fixed u x) (hy : fixed u y) : fixed u (attach x y) := by
  intro i j
  rw [attach_move,attach_move,hx i j,hy i j]
  funext t
  simp only [attach,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Mass
end
end KSFinal
