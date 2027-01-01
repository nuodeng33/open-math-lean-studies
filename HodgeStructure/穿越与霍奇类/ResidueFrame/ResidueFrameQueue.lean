import ResidueFramePower

namespace ResidueFrame

variable {V : Type*} [AddCommGroup V] {N : V →+ V} {e : ℕ}

def linearStep (N : V →+ V) (x : Ser V) := shift x - fun i => N (x i)

theorem constant_value (h : Killed N e) (v : V) : subst N e (unitAt v) = v := by
  rw [recurrence h,show dropFirst (unitAt v) = 0 from rfl,map_zero,map_zero,add_zero]
  rfl

theorem eval_shift (h : Killed N e) (x : Ser V) :
    subst N e (shift x) = N (subst N e x) := by
  rw [recurrence h,show dropFirst (shift x) = x from rfl,show shift x 0=0 from rfl,zero_add]

theorem eval_natural (N f : V →+ V) (e : ℕ) (x : Ser V)
    (hc : ∀ v, N (f v) = f (N v)) :
    subst N e (fun i => f (x i)) = f (subst N e x) := by
  induction e generalizing x with
  | zero => simp [subst]
  | succ e ih =>
    change f (x 0) + N (subst N e (fun i => f (dropFirst x i))) =
      f (x 0 + N (subst N e (dropFirst x)))
    rw [ih,hc,map_add]

theorem eval_zero (h : Killed N e) (x : Ser V) : subst N e (linearStep N x) = 0 := by
  rw [linearStep,map_sub,eval_shift h,eval_natural N N e x (fun _ => rfl),sub_self]

theorem step_null (h : Killed N e) (x : Ser V) (hx : linearStep N x=0) : x=0 := by
  have a : ∀ i, x i=N (x (i+1)) := fun i => congrFun (sub_eq_zero.mp hx) (i+1)
  have b (r i : ℕ) : x i=N^[r] (x (i+r)) := by
    induction r generalizing i with
    | zero => rfl
    | succ r ih =>
      rw [a i,ih (i+1),Function.iterate_succ_apply',show i+1+r=i+r.succ by omega]
  exact funext fun i => (b e i).trans (h _)

def quotientTail (N : V →+ V) (e : ℕ) (x : Ser V) : Ser V :=
  fun i => subst N e (fun j => x (i+1+j))

theorem division (h : Killed N e) (x : Ser V) :
    x=unitAt (subst N e x)+linearStep N (quotientTail N e x) := by
  ext i
  cases i with
  | zero =>
    change x 0= subst N e x + (0-N (subst N e (fun j => x (1+j))))
    rw [recurrence h x, show (fun j => x (1+j)) = dropFirst x from
        funext fun i => congrArg x (Nat.add_comm 1 i)]
    abel
  | succ i =>
    change x (i+1)=0+(subst N e (fun j => x (i+1+j))-N (subst N e (fun j => x (i+1+1+j))))
    rw [recurrence h,zero_add,show dropFirst (fun j => x (i+1+j)) =
        (fun j => x (i+1+1+j)) from funext fun j => congrArg x (show i+1+(j+1)=i+1+1+j by omega)]
    simp

end ResidueFrame
