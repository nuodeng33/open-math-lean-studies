import SixForce

namespace SixStep
variable {V R : Type*} [AddCommGroup V] [AddCommGroup R]
variable {A T W : V →+ V} {i last : ℕ} {x y : V}

def heads (r : Read A R last) (x : V) (v : R) : Prop :=
  ∀ j, j≤last → r.row j x = if j=0 then v else 0

theorem read_shift {r : Read A R last} {v : R}
    (he : heads r x v) (j k : ℕ) (hj : j≤last) :
    r.row j (walk A k x) = if j=k then v else 0 := by
  rcases le_or_gt k j with hk|hk
  · have u := advance r (j-k) k (by omega) x
    rw [Nat.sub_add_cancel hk] at u
    rw [u,he _ (by omega)]
    split_ifs <;> first | rfl | omega
  · rw [above r j k hk hj,ite_eq_right (Nat.ne_of_lt hk)]

theorem walk_add (A : V →+ V) (x y : V) (k : ℕ) :
    walk A k (x+y) = walk A k x + walk A k y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [walk,ih,map_add]

theorem walk_two (A : V →+ V) (x : V) (a b : ℕ) :
    walk A b (walk A a x) = walk A (a+b) x := by
  induction b with
  | zero => rfl
  | succ b ih => rw [walk,ih,Nat.add_succ,walk]

structure Basis (r : Read A R (4*i)) (s : Read A R (2*i-1))
    (x y : V) (v : R) : Prop where
  ex : heads r x v
  ey : heads r y 0
  fx : heads s x 0
  fy : heads s y v

variable {r : Read A R (4*i)} {s : Read A R (2*i-1)} {v : R}

theorem pair_gen (hb : Basis r s x y v)
    (a b t : ℕ) (ha : i-1+a≤4*i) (hf : i-1+b≤2*i-1) :
    let z := walk A t (walk A a x+walk A b y)
    r.row (i-1+a) z = s.row (i-1+b) z := by
  dsimp only
  rw [walk_add,walk_two,walk_two,map_add,map_add,read_shift hb.ex _ _ ha,
      read_shift hb.ey _ _ ha,read_shift hb.fx _ _ hf,read_shift hb.fy _ _ hf]
  split_ifs <;> first | omega | simp

theorem end_gen (hi : 0<i) (hb : Basis r s x y v) (t : ℕ) :
    r.row (i-1+i) (walk A t (walk A i y)) =
    s.row (i-1) (walk A t (walk A i y)) := by
  rw [walk_two,read_shift hb.ey _ _ (by omega),read_shift hb.fy _ _ (by omega)]
  simp [show i-1≠i+t by omega]

end SixStep
