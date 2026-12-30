import TwinConnected

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} [DecidableEq I]
  {E : I → I → ℤˣ → Prop}

def singleTag (i : I) (s : ℤˣ) (e : I → ℤˣ) (k : I) :=
  (if k=i then s else 1) * e k

def first (x : Lifted I) : I → I := fun i => (x i).1
def signs (x : Lifted I) : I → ℤˣ := fun i => (x i).2

def joined (f : I → I) (a : I → ℤˣ) : Lifted I := fun i => (f i,a i)

theorem move_order (i j : I) (s : ℤˣ) (x : Lifted I) :
    first (move i j s x) = (first x) ∘ Equiv.swap i j := by
  funext k
  simp [first,move,Equiv.swap_apply_def,apply_ite Prod.fst,apply_ite x,tag]

theorem move_sign {i j : I} (hn : i ≠ j) (s : ℤˣ) (x : Lifted I) :
    signs (move i j s x) = singleTag i s (singleTag j s (signs x ∘ Equiv.swap i j)) := by
  funext k
  by_cases ha : k = i
  · subst k; simp [signs,move,singleTag,hn,tag]
  by_cases hb : k = j
  · subst k; simp [signs,move,singleTag,hn.symm,tag]
  simp [move,ha,hb,signs,singleTag,Equiv.swap_apply_of_ne_of_ne]

variable [Fintype I]

theorem single_product (i : I) (s : ℤˣ) (a : I → ℤˣ) :
    ∏ k, singleTag i s a k = s * ∏ k, a k := by
  unfold singleTag
  rw [prod_mul_distrib]
  simp

theorem move_product {i j : I} (hn : i ≠ j) (s : ℤˣ) (x : Lifted I) :
    ∏ k, signs (move i j s x) k = ∏ k, signs x k := by
  rw [move_sign hn,single_product,single_product,← mul_assoc,Int.units_mul_self,one_mul]
  exact Equiv.prod_comp _ _

theorem preserve (hc : Connected E) {x y : Lifted I} (h : Travel E x y) :
    ∏ k, signs x k = ∏ k, signs y k := by
  induction h with
  | stay => rfl
  | go x he => exact (move_product (hc.1 _ _ _ he) _ _).symm
  | comp _ _ h k => exact h.trans k

theorem reorder (hc : Connected E) (x : Lifted I) (σ : Equiv.Perm I) :
    Travel E x (x ∘ σ) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact Travel.stay x
  | mul_swap f i j hn ih =>
    have h : x ∘ (f * Equiv.swap i j : Equiv.Perm I) = move i j 1 (x ∘ f) := by
      funext a
      by_cases hi : a = i
      · subst a; simp [move,tag]
      by_cases hj : a = j
      · subst a; simp [move,tag,hn.symm]
      simp [move,hi,hj,Equiv.swap_apply_of_ne_of_ne]
    rw [h]
    exact Travel.comp ih (connected_moves hc hn 1 _)

end
end RulingTrace
