import JetWords.Numeric
import Lean

/-! The integer loop without the interval library. See Passage for the
    equality with the original signed checker on both published graphs. -/
namespace JetWords.Slim

inductive GraphOp where
 | input (i:ℕ)
 | const (a b:ℤ)
 | add (i j:ℕ)
 | sub (i j:ℕ)
 | mul (i j:ℕ)

structure Input where
  center : ℤ
  coeff : Array ℤ
  deriving Inhabited

def Input.atIndex (x : Input) (i : ℕ) : ℤ := x.coeff.getD i 0

def Input.pack (x : Input) (m : Layout) (i : ℕ) : Packed :=
  let js := List.range m.n
  initial m i x.center
    (js.map (fun j => x.atIndex j * singleton j)).sum
    (js.map (fun j => x.atIndex j * singleton (m.n*j))).sum
    (js.map (fun j => |x.atIndex j|)).sum

/-- The most recent result is at the head of the list. Every instruction
has a separate error coordinate, even when that coordinate is unused. -/
structure State where
  count : ℕ
  store : List Packed
  ok : Bool

def State.atIndex (s : State) (i : ℕ) : Packed :=
  s.store.getD (s.count-(i+1)) default

def start : State := ⟨0,[],true⟩

def opValue (m : Layout) (data : Array Input) (s : State) : GraphOp → Packed
  | .input j => (data.getD j default).pack m s.count
  | .const a b => initial m s.count ((a*scale)/b) 0 0 0
  | .add j k => plus m (s.atIndex j) (s.atIndex k)
  | .sub j k => minus m (s.atIndex j) (s.atIndex k)
  | .mul j k => times m s.count (s.atIndex j) (s.atIndex k)

def validOp (n : ℕ) : GraphOp → Bool
  | .input _ => true
  | .const _ b => decide (0 < b)
  | .add i j | .sub i j | .mul i j => decide (i < n ∧ j < n)

def pushNode (m : Layout) (data : Array Input) (s : State) (op : GraphOp) : State :=
  let z := opValue m data s op
  ⟨s.count+1,z::s.store,(s.ok && validOp s.count op) && z.bounded⟩

def evaluate (m : Layout) (data : Array Input) (ops : Array GraphOp) : State :=
  ops.toList.foldl (pushNode m data) start

structure Test where
  arity : ℕ
  offset : ℕ
  matrix : Array (Array ℤ)
  denominator : ℤ
  radius : Array (ℤ × ℤ)
  guard : Bool

def Test.weight (d : Test) (i j : ℕ) : ℤ :=
  (d.matrix.getD i #[]).getD j 0

def Test.r (d : Test) (i : ℕ) := d.radius.getD i (0,0)

def Test.accumulate (d : Test) (s : State) (ends : Array ℕ) (i : ℕ) : Row :=
  (List.range d.arity).foldr (fun j r =>
    rowAdd (d.weight i j) (s.atIndex (ends.getD j 0)) r) startRow

def Test.line (d : Test) (m : Layout) (s : State) (ends : Array ℕ) (i : ℕ) : Bool :=
  checkRow m (d.accumulate s ends i) (d.offset + i)
    ((d.r i).1 * d.denominator * scale) (d.r i).2

def guardPositive (u : Packed) : Bool := decide (u.l+u.h < u.c)

def Test.success (d : Test) (m : Layout) (s : State) (ends : Array ℕ) : Bool :=
  (decide (0 < d.denominator) &&
   (List.range d.arity).all (fun j => decide (ends.getD j 0 < s.count))) &&
   ((List.range d.arity).all (d.line m s ends) &&
    (!d.guard || (decide (ends.getD d.arity 0 < s.count) &&
       guardPositive (s.atIndex (ends.getD d.arity 0)))))

def accepts (m : Layout) (data : Array Input) (ops : Array GraphOp)
    (ends : Array ℕ) (d : Test) : Bool :=
  let s := evaluate m data ops
  ((m.valid && decide (ops.size ≤ m.k)) && s.ok) && d.success m s ends

scoped instance packedDecision : DecidableEq Packed
  | ⟨a,b,c,d,e,f⟩, ⟨u,v,w,x,y,z⟩ =>
    decidable_of_iff (a = u ∧ b = v ∧ c = w ∧ d = x ∧ e = y ∧ f = z)
      (by simp only [Packed.mk.injEq])

deriving instance DecidableEq for State

def before (m : Layout) (xs : Array Input) (g : Array GraphOp) (n : ℕ) : State :=
  (g.toList.take n).foldl (pushNode m xs) start

def block (m : Layout) (xs : Array Input) (g : Array GraphOp) (i len : ℕ) (s : State) :
    State := ((g.toList.drop i).take len).foldl (pushNode m xs) s

theorem join {m : Layout} {xs : Array Input} {g : Array GraphOp} {i len : ℕ} {s t : State}
    (hi : before m xs g i = s) (ht : block m xs g i len s = t) :
    before m xs g (i+len) = t := by
  unfold before at hi ⊢
  rw [List.take_add, List.foldl_append, hi]
  exact ht

theorem finish {m : Layout} {xs : Array Input} {g : Array GraphOp} {n : ℕ} {s : State}
    (h : before m xs g n = s) (hs : g.size ≤ n) : evaluate m xs g = s := by
  unfold before at h
  rw [List.take_of_length_le (by simpa using hs : g.toList.length ≤ n)] at h
  exact h

def sectionView (n : ℕ) (s : State) : State := ⟨s.count,s.store.take n,s.ok⟩

private theorem pushed_store (m : Layout) (xs : Array Input)
    (s : State) (ops : List GraphOp) :
    ((ops.foldl (pushNode m xs) s).store.drop ops.length) = s.store := by
  induction ops generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldl_cons, List.length_cons, ← List.drop_drop (i:=1), ih]
    rfl

theorem block_eq {m : Layout} {xs : Array Input} {g : Array GraphOp}
    {i n : ℕ} {s t : State} (hn : i+n ≤ g.size)
    (h : sectionView n (block m xs g i n s) = sectionView n t)
    (ht : t.store.drop n = s.store) : block m xs g i n s = t := by
  have hd : (block m xs g i n s).store.drop n = s.store := by
    have hl : ((g.toList.drop i).take n).length = n := by simp; omega
    simpa only [hl, block] using pushed_store m xs s ((g.toList.drop i).take n)
  have hh : ∀ a b : State, sectionView n a = sectionView n b →
      a.store.drop n = b.store.drop n → a = b := by
    rintro ⟨p,A,t⟩ ⟨q,B,u⟩ hv hab
    simp only [sectionView, State.mk.injEq] at hv
    obtain ⟨rfl,hv,rfl⟩ := hv
    change A.drop n = B.drop n at hab
    have he : A = B := by
      calc
        A = A.take n ++ A.drop n := (List.take_append_drop _ _).symm
        _ = B.take n ++ B.drop n := congrArg₂ List.append hv hab
        _ = B := List.take_append_drop _ _
    rw [he]
  exact hh _ _ h (hd.trans ht.symm)

open Lean

def integerExpr (z : Int) : Expr :=
  match z with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def strided (m : Layout) (a : ℤ) : ℤ :=
  let b := (2:ℤ)^160
  let copies := (a + b * m.short) * ones (m.n - 1) m.n
  let masks := (2*b - 1) * m.tall
  Int.ofNat (copies.toNat &&& masks.toNat) - b * m.tall

def encodeLive (m : Layout) (c a q l h : ℤ) : Packed :=
  ⟨c, a, strided m a, q, l, h⟩

def encodeInitial (m : Layout) (i : ℕ) (c a l : ℤ) : Packed :=
  initial m i c a (strided m a) l

def liveExpr (layout : Name) (m : Layout) (i : ℕ) (p : Packed) : Expr :=
  if p.q = (↑m.n+1) * singleton (m.n*m.n+i) ∧ p.h = ↑m.n + 1 then
    mkApp5 (mkConst ``encodeInitial) (mkConst layout) (mkRawNatLit i)
      (integerExpr p.c) (integerExpr p.a) (integerExpr p.l)
  else
    mkApp6 (mkConst ``encodeLive) (mkConst layout) (integerExpr p.c) (integerExpr p.a)
      (integerExpr p.q) (integerExpr p.l) (integerExpr p.h)

def proposeLive (layout : Name) (m : Layout) (s : State)
    (len : ℕ) (live : List ℕ) : Expr :=
  let ns := (s.store.take len).zipIdx
  let cons := mkApp (mkConst ``List.cons [Level.zero]) (mkConst ``Packed)
  ns.foldr (fun t ps =>
    let j := s.count-(t.2+1)
    let entry := if live.contains j then liveExpr layout m j t.1 else
      mkApp6 (mkConst ``Packed.mk) (integerExpr 0) (integerExpr 0) (integerExpr 0)
        (integerExpr 0) (integerExpr 0) (integerExpr 0)
    mkApp2 cons entry ps) (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Packed))

def carryLive (prev raw table : Name) (stop len : ℕ) (live : List ℕ) : Expr :=
  let tail := mkApp (mkConst ``State.store) (mkConst prev)
  let cons := mkApp (mkConst ``List.cons [Level.zero]) (mkConst ``Packed)
  let cells := (List.range len).foldr (fun i ps =>
    let j := stop-(i+1)
    let entry := if live.contains j then
      mkApp2 (mkConst ``State.atIndex) (mkConst table) (mkRawNatLit j)
    else
      mkApp2 (mkConst ``State.atIndex) (mkConst raw) (mkRawNatLit j)
    mkApp2 cons entry ps) tail
  mkApp3 (mkConst ``State.mk) (mkRawNatLit stop) cells (mkConst ``Bool.true)

end JetWords.Slim
