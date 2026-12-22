module

public import Generic32.MultiplicationFivefold

@[expose] public section

/-! Translation of the input preserves each individual raw wire image.
The proof changes every normalized operand in its own lower register
space. Its constant term is absorbed after the product is taken. -/
namespace MultiplicationBudget.WireTranslation
open Polynomial MultiplicationBudget.Normal Rank32
noncomputable section

private inductive Schedule
  | finish
  | gate (left right : ℕ) (next : Schedule)

private def schedule (s : Shape) : Schedule :=
  .gate 1 1 (.gate 2 2 (.gate 3 3 (.gate 3 4 (match s with
    | .square16 => .gate 3 5 (.gate 6 6 .finish)
    | .product20 => .gate 4 5 (.gate 5 6 .finish)
    | .product24 => .gate 5 5 (.gate 4 6 .finish)))))

private def Weights : Schedule → Type
  | .finish => ℝ × (Fin 7→ℝ)
  | .gate i j next => (Fin (i-1)→ℝ) × (Fin (j-1)→ℝ) × Weights next

private def extendRow (b : ℝ[X]) : List ℝ[X] → List ℝ → ℝ[X]
  | x::xs, v::vs => extendRow b xs vs+C v*x
  | _,_ => b

private theorem extend_eq (b : ℝ[X]) (xs : List ℝ[X]) (vs : List ℝ) :
    extendRow b xs vs=b+linearPart xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp [extendRow,linearPart]
  | cons x xs ih =>
    cases vs <;> simp [extendRow,linearPart,ih,smul_eq_C_mul]
    abel

private def factorRow (xs : List ℝ[X]) (k : ℕ) (v : Fin (k-1)→ℝ) : ℝ[X] :=
  match xs.drop (xs.length-k) with
  | [] => 1
  | y::ys => extendRow y ys (List.ofFn v)

private theorem factorRow_mem (xs : List ℝ[X]) (k : ℕ) (hk : k≤xs.length) (v : Fin (k-1)→ℝ) :
    factorRow xs k v ∈ spanList xs := by
  convert factor_mem xs k hk (List.ofFn v) using 1
  unfold factorRow Normal.factor
  cases xs.drop (xs.length-k) <;> simp [extend_eq]

private def run (xs : List ℝ[X]) : (s : Schedule) → Weights s → ℝ[X]
  | .finish, w => extendRow (C w.1) xs (List.ofFn w.2)
  | .gate i j next, w => run ((factorRow xs i w.1)*(factorRow xs j w.2.1)::xs) next w.2.2

private def encode (s : Shape) (z : Fin 35→ℝ) : Weights (schedule s) :=
  let out := (z 27,![z 34,z 33,z 32,z 31,z 30,z 29,z 28])
  ( ![],![],![z 0],![z 1],![z 3,z 2],![z 5,z 4],![z 7,z 6],![z 10,z 9,z 8],
    match s with
    | .square16 => (![z 12,z 11],![z 16,z 15,z 14,z 13],![z 21,z 20,z 19,z 18,z 17],![z 26,z 25,z 24,z 23,z 22],out)
    | .product20 => (![z 13,z 12,z 11],![z 17,z 16,z 15,z 14],![z 21,z 20,z 19,z 18],![z 26,z 25,z 24,z 23,z 22],out)
    | .product24 => (![z 14,z 13,z 12,z 11],![z 18,z 17,z 16,z 15],![z 21,z 20,z 19],![z 26,z 25,z 24,z 23,z 22],out))

private theorem run_wire (s : Shape) (z : Fin 35→ℝ) :
    run [Polynomial.X] (schedule s) (encode s z)=wire s (fun j=>C (z j)) X := by
  cases s <;> rfl

private theorem encode_surj (s : Shape) : Function.Surjective (encode s) := by
  cases s
  all_goals rintro ⟨aa,ab,ba,bb,ca,cb,da,db,ea,eb,fa,fb,y,o⟩
  case square16 =>
    refine ⟨![ba 0,bb 0,ca 1,ca 0,cb 1,cb 0,da 1,da 0,db 2,db 1,db 0,ea 1,ea 0,eb 3,eb 2,eb 1,eb 0,
      fa 4,fa 3,fa 2,fa 1,fa 0,fb 4,fb 3,fb 2,fb 1,fb 0,y,o 6,o 5,o 4,o 3,o 2,o 1,o 0],?_⟩
    dsimp only [encode]
    repeat' apply Prod.ext
    all_goals first | rfl | (funext i; fin_cases i <;> rfl)
  case product20 =>
    refine ⟨![ba 0,bb 0,ca 1,ca 0,cb 1,cb 0,da 1,da 0,db 2,db 1,db 0,ea 2,ea 1,ea 0,eb 3,eb 2,eb 1,eb 0,
      fa 3,fa 2,fa 1,fa 0,fb 4,fb 3,fb 2,fb 1,fb 0,y,o 6,o 5,o 4,o 3,o 2,o 1,o 0],?_⟩
    dsimp only [encode]
    repeat' apply Prod.ext
    all_goals first | rfl | (funext i; fin_cases i <;> rfl)
  case product24 =>
    refine ⟨![ba 0,bb 0,ca 1,ca 0,cb 1,cb 0,da 1,da 0,db 2,db 1,db 0,ea 3,ea 2,ea 1,ea 0,
      eb 3,eb 2,eb 1,eb 0,fa 2,fa 1,fa 0,fb 4,fb 3,fb 2,fb 1,fb 0,y,o 6,o 5,o 4,o 3,o 2,o 1,o 0],?_⟩
    dsimp only [encode]
    repeat' apply Prod.ext
    all_goals first | rfl | (funext i; fin_cases i <;> rfl)

private inductive Flag (t : ℝ) : List ℝ[X] → List ℝ[X] → Prop
  | nil : Flag t [] []
  | cons {xs ys : List ℝ[X]} {x y : ℝ[X]} (tail : Flag t xs ys)
      (error : taylor t x-y ∈ spanList ys) : Flag t (x::xs) (y::ys)

private theorem Flag.length {t xs ys} (h : Flag t xs ys) : xs.length=ys.length := by
  induction h <;> simp_all

private theorem Flag.drop {t xs ys} (h : Flag t xs ys) (n : ℕ) :
    Flag t (xs.drop n) (ys.drop n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | cons tail err ih =>
    cases n with
    | zero => simpa using Flag.cons tail err
    | succ k => simpa using ih k

private theorem Flag.linear {t xs ys} (h : Flag t xs ys) (w : List ℝ) :
    taylor t (linearPart xs w)∈spanList ys := by
  induction h generalizing w with
  | nil => cases w <;> simp [linearPart]
  | @cons xs ys x y tail err ih =>
    cases w with
    | nil => simp [linearPart]
    | cons c cs =>
      have hx : taylor t x∈spanList (y::ys) := by
        rw [show taylor t x=(taylor t x-y)+y by abel]
        exact (spanList _).add_mem (tail_le y ys err) (head_mem y ys)
      simp only [linearPart,map_add,smul_eq_C_mul,taylor_mul,taylor_C]
      exact (spanList _).add_mem (by simpa only [←smul_eq_C_mul] using (spanList _).smul_mem c hx)
        (tail_le y ys (ih cs))

private theorem list_weights (w : List ℝ) (k : ℕ) (h : w.length=k) :
    ∃ f : Fin k→ℝ, List.ofFn f=w := by subst k; exact ⟨w.get,List.ofFn_get _⟩

private theorem Flag.operand {t xs ys} (h : Flag t xs ys) (i : ℕ) (lo : 0 < i) (hi : i≤xs.length)
    (w : Fin (i-1)→ℝ) : ∃ b : ℝ, ∃ u : Fin (i-1)→ℝ, taylor t (factorRow xs i w)=factorRow ys i u+C b := by
  let k := xs.length-i
  have lens : (xs.drop k).length=i := by rw [List.length_drop]; dsimp only [k]; omega
  have hd := h.drop k
  unfold factorRow
  rw [←h.length]
  change ∃ b u, taylor t (match xs.drop k with | []=>1 | a::as => extendRow a as (List.ofFn w)) =
    (match ys.drop k with | []=>1 | a::as => extendRow a as (List.ofFn u))+C b
  generalize ex : xs.drop k=xs' at hd lens ⊢
  generalize ey : ys.drop k=ys' at hd ⊢
  cases hd with
  | nil => simp at lens; omega
  | @cons as bs a b tail err =>
    have mem := (spanList bs).add_mem err (tail.linear (List.ofFn w))
    obtain ⟨c,ds,sz,hds⟩ := repr_linear mem
    obtain ⟨u,eu⟩ := list_weights ds (i-1) (by have := tail.length; simp at lens; omega)
    refine ⟨c,u,?_⟩
    simp only [extend_eq,map_add,eu]
    linear_combination hds

private def valid (n : ℕ) : Schedule → Prop
  | .finish => n=7
  | .gate i j next => 0 < i ∧ i≤n ∧ 0 < j ∧ j≤n ∧ valid (n+1) next

private theorem rebase {t : ℝ} (s : Schedule) {xs ys : List ℝ[X]} (h : Flag t xs ys)
    (ok : valid xs.length s) (w : Weights s) : ∃ w' : Weights s, taylor t (run xs s w)=run ys s w' := by
  induction s generalizing xs ys with
  | finish =>
    have mem := (spanList ys).add_mem (c_mem ys w.1) (h.linear (List.ofFn w.2))
    obtain ⟨b,bs,len,eq⟩ := repr_linear mem
    obtain ⟨v,ev⟩ := list_weights bs 7 (by change xs.length=7 at ok; rw [len,←h.length,ok])
    exact ⟨(b,v),by simp only [run,extend_eq,map_add,taylor_C,ev]; exact eq⟩
  | gate i j next ih =>
    obtain ⟨il,ihigh,jl,jhigh,other⟩ := ok
    obtain ⟨a,u,left⟩ := h.operand i il ihigh w.1
    obtain ⟨b,v,right⟩ := h.operand j jl jhigh w.2.1
    have iu := factorRow_mem ys i (h.length ▸ ihigh) u
    have iv := factorRow_mem ys j (h.length ▸ jhigh) v
    have prod : taylor t (factorRow xs i w.1*factorRow xs j w.2.1) -
        factorRow ys i u*factorRow ys j v ∈ spanList ys := by
      rw [taylor_mul,left,right]
      have eq : (factorRow ys i u+C a)*(factorRow ys j v+C b)-factorRow ys i u*factorRow ys j v =
          a • factorRow ys j v+b • factorRow ys i u+C (a*b) := by simp only [smul_eq_C_mul,map_mul]; ring
      rw [eq]
      exact (spanList _).add_mem ((spanList _).add_mem ((spanList _).smul_mem a iv) ((spanList _).smul_mem b iu))
        (c_mem _ _)
    obtain ⟨w',eq⟩ := ih (.cons h prod) other w.2.2
    exact ⟨(u,v,w'),eq⟩

/-- Translating the input of any real raw wire yields another assignment of
the same shape, including for degenerate parameter choices. -/
theorem taylor_wire (s : Shape) (z : Fin 35→ℝ) (t : ℝ) :
    ∃ z' : Fin 35→ℝ, taylor t (wire s (fun i=>C (z i)) X)=wire s (fun i=>C (z' i)) X := by
  have h : Flag t [Polynomial.X] [Polynomial.X] := .cons .nil (by
    simpa [taylor_X] using (c_mem ([] : List ℝ[X]) t))
  have good : valid ([Polynomial.X] : List ℝ[X]).length (schedule s) := by
    cases s <;> simp [schedule,valid]
  obtain ⟨w,eq⟩ := rebase (schedule s) h good (encode s z)
  obtain ⟨z',rfl⟩ := encode_surj s w
  exact ⟨z',by simpa only [run_wire] using eq⟩

end
end MultiplicationBudget.WireTranslation
