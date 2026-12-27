import JetWords.Engine
import Lean

/-!
A proposed state is ordinary data. Its defining expression uses only
integer literals, constructors and the old store. Each block equation is
checked by kernel reduction, including the accumulated Boolean result.
-/
namespace JetWords
open ChapterSixVolume

deriving instance DecidableEq for Packed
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

def packedExpr (p : Packed) : Expr :=
  mkApp6 (mkConst ``Packed.mk) (integerExpr p.c) (integerExpr p.a) (integerExpr p.wide)
    (integerExpr p.q) (integerExpr p.l) (integerExpr p.h)

/-- Reify the proposed integer outputs for a block. The old part of the
store is referenced by name so data are included only once. -/
def proposeBlock (old : Name) (s : State) (i len : ℕ) : Expr :=
  let tail := mkApp (mkConst ``State.store) (mkConst old)
  let ns := (s.store.drop (s.count - (i+len))).take len
  let cons := mkApp (mkConst ``List.cons [Level.zero]) (mkConst ``Packed)
  let cells := ns.foldr (fun p ps => mkApp2 cons (packedExpr p) ps) tail
  mkApp3 (mkConst ``State.mk) (mkRawNatLit (i+len)) cells (mkConst ``Bool.true)

end JetWords
