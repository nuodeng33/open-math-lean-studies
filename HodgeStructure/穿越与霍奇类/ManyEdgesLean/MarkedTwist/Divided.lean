namespace MarkedTwist

variable {R : Type} [Lean.Grind.Field R]

def sumList (g : R → R) : List R → R
  | [] => 0
  | x::xs => g x + sumList g xs

theorem agree (g h : R → R) (xs : List R)
    (p : ∀ x ∈ xs, g x = h x) : sumList g xs = sumList h xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [sumList,sumList,p a (by simp), ih (by grind)]

theorem zeroSum (g : R → R) (xs : List R)
    (p : ∀ x ∈ xs, g x = 0) : sumList g xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [sumList,p a (by simp), ih (by grind)]
    grind

theorem mixSum (a b : R) (g h : R → R) (xs : List R) :
    sumList (fun x => a*g x+b*h x) xs = a*sumList g xs + b*sumList h xs := by
  induction xs with
  | nil => simp only [sumList]; grind
  | cons x xs ih => simp only [sumList,ih]; grind

variable [DecidableEq R]

def slope (x : R) : List R → R
  | [] => 1
  | y::ys => if x=y then slope x ys else (x-y)*slope x ys

def DD (xs : List R) (g : R → R) : R := sumList (fun x => g x / slope x xs) xs

theorem mix (a b : R) (g h : R → R) (xs : List R) :
    DD xs (fun x => a*g x+b*h x) = a*DD xs g + b*DD xs h := by
  unfold DD
  rw [←mixSum]
  apply agree
  intro x _
  simp only [Lean.Grind.Field.div_eq_mul_inv]
  grind

theorem remove (a : R) (xs : List R) (h : a ∉ xs) (g : R → R) :
    DD (a::xs) (fun x => (x-a)*g x) = DD xs g := by
  unfold DD
  rw [sumList]
  have t : (a-a)*g a / slope a (a::xs) = 0 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]
    grind
  rw [t, Lean.Grind.AddCommMonoid.zero_add]
  apply agree
  intro x hx
  have ne : x ≠ a := by grind
  have nz : x-a ≠ 0 := by grind
  rw [slope, ite_eq_right ne]
  by_cases z : slope x xs = 0
  · rw [z]
    simp only [Lean.Grind.Field.div_eq_mul_inv]
    grind
  have n : (x-a)*slope x xs ≠ 0 := by grind
  have u := Lean.Grind.Field.mul_inv_cancel n
  have v := Lean.Grind.Field.mul_inv_cancel z
  simp only [Lean.Grind.Field.div_eq_mul_inv]
  grind

theorem swap (a b : R) (xs : List R) (g : R → R) :
    DD (a::b::xs) g = DD (b::a::xs) g := by
  have sl (x : R) : slope x (a::b::xs) = slope x (b::a::xs) := by
    simp only [slope]
    grind
  have zs := agree (fun x => g x / slope x (a::b::xs))
                    (fun x => g x / slope x (b::a::xs)) xs (by intro x _; rw [sl])
  unfold DD
  rw [sumList,sumList,zs,sl a,sl b]
  simp only [sumList]
  grind

theorem const_shift (a b : R) (xs : List R) (h : (a::b::xs).Nodup) :
    (b-a)*DD (a::b::xs) (fun _ => (1:R)) =
    DD (b::xs) (fun _ => (1:R)) - DD (a::xs) (fun _ => (1:R)) := by
  have H := List.nodup_cons.mp h
  have g : b ∉ a::xs := by grind
  rw [← remove a (b::xs) H.1, ← remove b (a::xs) g, swap b a]
  have eq : (fun x : R => (b-a)*1+0*1) =
      (fun x => 1*((x-a)*1)+(-1)*((x-b)*1)) := by
    funext x
    grind
  have u := mix (b-a) 0 (fun _ => (1:R)) (fun _ => (1:R)) (a::b::xs)
  have v := mix 1 (-1) (fun x => (x-a)*1) (fun x => (x-b)*1) (a::b::xs)
  rw [eq] at u
  grind

theorem constantAux (k : Nat) (xs : List R) (h : xs.Nodup) (len : xs.length=k+1) :
    DD xs (fun _ => (1:R)) = if k=0 then 1 else 0 := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at len
    | cons a as =>
      have o : as = [] := by simp at len; exact len
      subst as
      simp only [DD, sumList, slope]
      grind
  | succ k ih =>
    cases xs with
    | nil => simp at len
    | cons a as =>
      cases as with
      | nil => simp at len
      | cons b bs =>
        have A := ih (b::bs) (by grind) (by simp at len; simpa using len)
        have B := ih (a::bs) (by grind) (by simp at len; simpa using len)
        have E := const_shift a b bs h
        have N : b ≠ a := by grind
        rw [A,B] at E
        grind

theorem constant_zero (xs : List R) (h : xs.Nodup) (len : 2 ≤ xs.length) :
    DD xs (fun _ => (1:R)) = 0 := by
  rw [constantAux (xs.length-1) xs h (by omega)]
  split <;> first | omega | rfl

theorem next_value (a s t : R) (xs : List R) (h : a ∉ xs)
    (g : R → R) (u : DD xs g = 0) (v : DD (a::xs) g = 0) :
    DD (a::xs) (fun x => (s*x-t)*g x) = 0 := by
  have eq : (fun x => (s*x-t)*g x) =
      (fun x => s*((x-a)*g x)+(s*a-t)*g x) := by funext x; grind
  rw [eq,mix,remove a xs h,u,v]
  grind

theorem vanish_pow (k : Nat) (xs : List R) (h : xs.Nodup) (len : k+2 ≤ xs.length) :
    DD xs (fun x => x^k) = 0 := by
  induction k generalizing xs with
  | zero =>
    simp only [Lean.Grind.Semiring.pow_zero]
    exact constant_zero _ h len
  | succ k ih =>
    cases xs with
    | nil => simp at len
    | cons a as =>
      obtain ⟨ne, hn⟩ := List.nodup_cons.mp h
      have A := ih as hn (by simp at len; omega)
      have B := ih (a::as) h (by omega)
      have eq : (fun x : R => x^(k+1)) =
          (fun x => (1*x-0)*x^k) := by
        funext x
        rw [Lean.Grind.Semiring.pow_succ]
        grind
      rw [eq]
      exact next_value a 1 0 as ne _ A B

def polynomial (x : R) : List (R × R) → R
  | [] => 1
  | p::ps => (p.1*x-p.2)*polynomial x ps

theorem vandermonde (k : Nat) (ps : List (R × R)) (xs : List R)
    (h : xs.Nodup) (len : k+ps.length+2 ≤ xs.length) :
    DD xs (fun x => x^k * polynomial x ps) = 0 := by
  induction ps generalizing xs with
  | nil =>
    simp only [polynomial, Lean.Grind.Semiring.mul_one]
    exact vanish_pow k xs h (by simpa using len)
  | cons p ps ih =>
    cases xs with
    | nil => simp at len
    | cons a as =>
      obtain ⟨ne, hn⟩ := List.nodup_cons.mp h
      have A := ih as hn (by simp at len; omega)
      have B := ih (a::as) h (by simp at len; simp; omega)
      have eq : (fun x => x^k * polynomial x (p::ps)) =
          (fun x => (p.1*x-p.2)*(x^k * polynomial x ps)) := by
        funext x
        rw [polynomial]
        grind
      rw [eq]
      exact next_value a p.1 p.2 as ne _ A B

end MarkedTwist
