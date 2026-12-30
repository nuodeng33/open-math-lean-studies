import Std

/-!
Uniform constants in descent across arbitrary intersections.
The geometry supplies one-step gluing on a reduced base, lifting
of signed classes through nilpotents, and detection by local pieces.
The exponent and simultaneous choice are deduced by dimension induction.
-/
namespace Signed

universe u

structure Sites where
  D : Type u
  V : D → Type u
  dim : D → Nat
  simple : D → Prop
  bottom : ∀ d, dim d = 0 → simple d
  N : Nat
  L : Nat
  P : ∀ d, V d → V d
  mul : ∀ d, Nat → V d → V d
  ok : ∀ d, Nat → V d → Prop
  same : ∀ d, V d → V d → Prop
  idem : ∀ d x, P d (P d x) = mul d N (P d x)
  act : ∀ d n x, P d (mul d n x) = mul d n (P d x)
  compose : ∀ d n m x, mul d n (mul d m x) = mul d (n*m) x
  pSame : ∀ d x y, same d x y → ∀ n, same d (mul d n (P d x)) (mul d n (P d y))
  both : ∀ d a x y, ok d a x → ok d a y → same d x y
  basic : ∀ d, simple d → ∀ a, ∃ x, ok d a x
  basicEq : ∀ d, simple d → ∀ x y, same d x y → P d x = P d y

  J : D → Type u
  face : ∀ d, J d → D
  I : ∀ d, J d → Type u
  piece : ∀ d j, I d j → D
  lower : ∀ d, ¬simple d → ∀ j, dim (face d j) < dim d
  lower' : ∀ d, ¬simple d → ∀ j i, dim (piece d j i) < dim d
  res : ∀ d j, V d → V (face d j)
  resP : ∀ d j x n, res d j (mul d n (P d x)) =
    mul (face d j) n (P (face d j) (res d j x))
  resSame : ∀ d j x y, same d x y → same (face d j) (res d j x) (res d j y)
  cut : ∀ d j i, V (face d j) → V (piece d j i)
  cutP : ∀ d j i x n, cut d j i (mul (face d j) n (P (face d j) x)) =
    mul (piece d j i) n (P (piece d j i) (cut d j i x))
  cutOK : ∀ d j i x a, ok (face d j) a x → ok (piece d j i) a (cut d j i x)
  target : ∀ d j i, Nat → V (piece d j i)
  targetOK : ∀ d j i a, ok (piece d j i) a (target d j i a)
  targetP : ∀ d j i a b, mul (piece d j i) b (P (piece d j i) (target d j i a)) =
    target d j i (N*a*b)

  glue : ∀ d, ¬simple d → ∀ a,
    (∀ j, ∃ x, ∀ i, cut d j i x = target d j i a) → ∃ x, ok d (N*a) x
  detect : ∀ d, ¬simple d → ∀ x y, same d x y →
    (∀ j, res d j x = res d j y) → mul d (L*N) (P d x) = mul d (L*N) (P d y)
  sub : D → D → Prop
  pull : ∀ d e, sub e d → V d → V e
  pullP : ∀ d e h n x, pull d e h (mul d n (P d x)) = mul e n (P e (pull d e h x))
  pullOK : ∀ d e h n x, ok d n x → ok e n (pull d e h x)

variable (S : Sites)

def B : Nat → Nat
  | 0 => 1
  | d+1 => (S.L*S.N)*(B d*S.N)

def A : Nat → Nat
  | 0 => 1
  | d+1 => S.N*(S.N*A d*B S d)

theorem unique (k : Nat) (d : S.D) (hd : S.dim d ≤ k)
    (x y : S.V d) (hs : S.same d x y) :
    S.mul d (B S k) (S.P d x) = S.mul d (B S k) (S.P d y) := by
  induction k generalizing d with
  | zero =>
    rw [S.basicEq d (S.bottom d (by omega)) x y hs]
  | succ k ih =>
    by_cases h : S.simple d
    · rw [S.basicEq d h x y hs]
    have hr := S.detect d h _ _ (S.pSame d x y hs (B S k)) (fun j => by
      rw [S.resP,S.resP]
      exact ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (S.lower d h j) hd)) _ _
        (S.resSame d j x y hs))
    simpa only [S.act,S.idem,S.compose,B] using hr

theorem lift (k : Nat) (d : S.D) (hd : S.dim d ≤ k) :
    ∃ x, S.ok d (A S k) x := by
  induction k generalizing d with
  | zero => exact S.basic d (S.bottom d (by omega)) _
  | succ k ih =>
    by_cases h : S.simple d
    · exact S.basic d h _
    apply S.glue d h (S.N*A S k*B S k)
    intro j
    obtain ⟨x,hx⟩ := ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (S.lower d h j) hd))
    refine ⟨S.mul _ (B S k) (S.P _ x), ?_⟩
    intro i
    rw [S.cutP,← S.targetP]
    apply unique S k _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (S.lower' d h j i) hd))
    exact S.both _ _ _ _ (S.cutOK d j i x _ hx) (S.targetOK d j i _)

theorem simultaneous (k : Nat) (bound : ∀ d, S.dim d ≤ k) :
    ∃ f : ∀ d, S.V d, (∀ d, S.ok d (A S k) (f d)) ∧
      ∀ d e h, S.pull d e h (S.mul d (B S k) (S.P d (f d))) =
        S.mul e (B S k) (S.P e (f e)) := by
  have hh := fun d => lift S k d (bound d)
  let f := fun d => Classical.choose (hh d)
  have hf : ∀ d, S.ok d (A S k) (f d) := fun d => Classical.choose_spec (hh d)
  refine ⟨f,hf,?_⟩
  intro d e h
  rw [S.pullP]
  exact unique S k e (bound e) _ _ (S.both _ _ _ _
    (S.pullOK d e h _ _ (hf d)) (hf e))

#print axioms unique
#print axioms lift
#print axioms simultaneous
end Signed
