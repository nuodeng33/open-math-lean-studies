namespace OneFactor

section
variable {R : Type} [Lean.Grind.Field R] {A B : Type}

def acc (g : A → R) : List A → R
  | [] => 0
  | h::t => g h + acc g t

theorem add_acc (f g : A → R) (xs : List A) :
    acc (fun x => f x + g x) xs = acc f xs + acc g xs := by
  induction xs with
  | nil => simp only [acc]; grind
  | cons a l ih => simp only [acc,ih]; grind

theorem scale_acc (f : A → R) (c : R) (xs : List A) :
    acc (fun x => c*f x) xs = c*acc f xs := by
  induction xs with
  | nil => simp only [acc]; grind
  | cons a l ih => simp only [acc,ih]; grind

theorem zero_acc (xs : List A) : acc (fun _ => (0:R)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp only [acc,ih]; grind

theorem swap (f : A → B → R) (xs : List A) (ys : List B) :
    acc (fun x => acc (f x) ys) xs = acc (fun y => acc (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp only [acc,zero_acc]
  | cons a l ih =>
    simp only [acc, ih]
    rw [add_acc]

theorem on_list (f g : A → R) (xs : List A) (h : ∀ i ∈ xs, f i = g i) :
    acc f xs = acc g xs := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    rw [acc,acc,h a (by simp),ih (by grind)]

theorem isolate (f : A → R) (xs : List A) (hn : xs.Nodup)
    (i : A) (hi : i ∈ xs) (h : ∀ j ∈ xs, j ≠ i → f j = 0) :
    acc f xs = f i := by
  induction xs with
  | nil => simp at hi
  | cons a l ih =>
    have hd := List.nodup_cons.mp hn
    rw [acc]
    by_cases ha : a = i
    · subst a
      have x := on_list f (fun _ => (0:R)) l (by grind)
      rw [x,zero_acc]
      grind
    · rw [h a (by simp) ha, ih hd.2 (by grind) (by grind)]
      grind

theorem concat_acc (f : A → R) (xs ys : List A) :
    acc f (xs ++ ys) = acc f xs + acc f ys := by
  induction xs with
  | nil => simp only [List.nil_append, acc]; grind
  | cons a l ih =>
    simp only [List.cons_append,acc,ih]
    grind

theorem geo (a : R) (n : Nat) :
    (a-1)*acc (fun i => a^i) (List.range n) = a^n-1 := by
  induction n with
  | zero => simp only [List.range_zero,acc,Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih =>
    rw [List.range_succ,concat_acc,acc,acc,Lean.Grind.Semiring.pow_succ]
    grind

def weight (n : Nat) (R : Type) [Lean.Grind.Field R] :=
    acc (fun i => (1:R)^i) (List.range n)

theorem prod_pow (x y : R) (k : Nat) : (x*y)^k = x^k*y^k := by
  induction k with
  | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind
  | succ k ih => simp only [Lean.Grind.Semiring.pow_succ,ih]; grind

theorem vanish (x y : R) (n : Nat) (h : x ≠ y) (hx : x^n=1)
    (hy : y^n=1) (hy' : y ≠ 0) :
    acc (fun i => (x*y⁻¹)^i) (List.range n) = 0 := by
  have m := prod_pow y y⁻¹ n
  rw [Lean.Grind.Field.mul_inv_cancel hy',hy] at m
  have z := geo (x*y⁻¹) n
  rw [prod_pow,hx] at z
  have p : (1:R)^n=1 := by
    clear m z hx hy
    induction n with
    | zero => rw [Lean.Grind.Semiring.pow_zero]
    | succ k ih => rw [Lean.Grind.Semiring.pow_succ,ih]; grind
  rw [p] at m
  grind

def test (d : R → R) (xs : List R) (k : Nat) :=
  acc (fun y => d y * (y⁻¹)^k) xs

theorem invert_at (d : R → R) (xs : List R) (n : Nat)
    (nd : xs.Nodup) (grp : ∀ y ∈ xs, y ≠ 0 ∧ y^n=1)
    (x : R) (hx : x ∈ xs) :
    acc (fun k => x^k * test d xs k) (List.range n) = d x * weight n R := by
  let f : Nat → R → R := fun k y => d y*(x*y⁻¹)^k
  have f1 (k : Nat) : x^k*test d xs k = acc (f k) xs := by
    unfold test
    rw [←scale_acc]
    apply on_list
    intro y _
    unfold f
    rw [prod_pow]
    grind
  rw [on_list _ (fun k => acc (f k) xs) _ (by intros; apply f1),swap f]
  rw [isolate _ xs nd x hx]
  · unfold f
    rw [Lean.Grind.Field.mul_inv_cancel (grp x hx).1,scale_acc]
    rfl
  · intro y hy h
    unfold f
    rw [scale_acc,vanish x y n (Ne.symm h) (grp x hx).2 (grp y hy).2 (grp y hy).1]
    grind

def signed (x : R) : Prop := x=0 ∨ x=1 ∨ x= -1

theorem lone (d : R → R) (xs : List R) (n : Nat)
    (nd : xs.Nodup) (grp : ∀ y ∈ xs, y ≠ 0 ∧ y^n=1)
    (hn : 1 < n) (hz : ∀ i, i < n → i ≠ 1 → test d xs i = 0)
    (x : R) (hx : x ∈ xs) : d x * weight n R = x*test d xs 1 := by
  rw [←invert_at d xs n nd grp x hx]
  rw [isolate _ (List.range n) List.nodup_range 1 (List.mem_range.mpr hn)]
  · grind
  · intro j hj ne
    rw [hz j (List.mem_range.mp hj) ne]
    grind

theorem no_denominator (d : R → R) (xs : List R) (n : Nat)
    (nd : xs.Nodup) (grp : ∀ y ∈ xs, y ≠ 0 ∧ y^n=1)
    (hn : 1 < n) (hnz : weight n R ≠ 0) (two : (2:R) ≠ 0) (three : (3:R) ≠ 0)
    (hz : ∀ i, i < n → i ≠ 1 → test d xs i = 0)
    (close : ∀ x ∈ xs, 2*x ∈ xs) (bits : ∀ x ∈ xs, signed (d x))
    (active : ∃ x ∈ xs, d x ≠ 0) : False := by
  obtain ⟨x,hx,nzx⟩ := active
  have h1 := lone d xs n nd grp hn hz x hx
  have h2 := lone d xs n nd grp hn hz (2*x) (close x hx)
  have h3 : d (2*x) = 2*d x := by grind
  have b1 := bits x hx
  have b2 := bits (2*x) (close x hx)
  unfold signed at b1 b2
  grind

end
end OneFactor
