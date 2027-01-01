import SixHead

namespace SixStep
variable {V R : Type*} [AddCommGroup V] [AddCommGroup R]
variable {A T W : V →+ V} {i : ℕ} {x y : V}
variable {r : Read A R (4*i)} {s : Read A R (2*i-1)} {v : R}

theorem obstruction (hi : 0<i) (hb : Basis r s x y v) (hv : v≠0)
    (hy : walk A (2*i) y=0)
    (ht : ∀ u,T (A u) = A (T u)+walk A i u)
    (h₁ : joint T r s x y (2*i+1) i)
    (h₂ : joint T r s x y i 0) : False := by
  let W : V →+ V := {
    toFun := walk A (i-1)
    map_zero' := by
      suffices a : ∀ j, walk A j (0:V)=0 from a _
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [walk,ih,map_zero]
    map_add' := fun a b => walk_add A a b _ }
  have hw (u : V) : W (A u) = A (W u) := by
    change walk A (i-1) (walk A 1 u) = walk A (i-1+1) u
    rw [walk_two,Nat.add_comm 1]
  have ht' (u : V) : T (A u) = A (T u)+A (W u) := by
    rw [ht]
    change A (T u)+walk A i u=A (T u)+walk A (i-1+1) u
    rw [Nat.sub_add_cancel hi]
  have xr : r.row (i-1) (W x)=v := by
    change r.row (i-1) (walk A (i-1) x)=v
    rw [read_shift hb.ex _ _ (by omega),ite_eq_left rfl]
  have ys : s.row (i-1) (W y)=v := by
    change s.row (i-1) (walk A (i-1) y)=v
    rw [read_shift hb.fy _ _ (by omega),ite_eq_left rfl]
  exact hv (xr.symm.trans (force hi r s hw ht' hy h₁ h₂ (xr.trans ys.symm)))

end SixStep
