import CoinSixtyEight
open CoinWord CoinRule CoinSixtyEight
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace CoinBridge

def result : List Nat := [1,13,53,77,157,161,169,185]
def s2 (a : Nat) : List Nat := spread 204 2 a ++ [102]
def s3 (a : Nat) : List Nat := spread 204 3 a
def pair (a : Nat) : List Nat := [a,204-a]

def two : List Nat := [8,12,16,32,33,93,83,67,64,59,57,55]
def threeIdx : List Nat := [1,9,13,60,53]
def pts : List Nat :=
  [3,8,9,12,15,16,18,21,24,27,32,33,38,39,45,45,55,57,59,60,
   64,66,67,69,70,76,81,83,86,90,93,94,102,102,102,102,102,102,102]
def lift : List Nat := target.map (fun x => 3*x)
def large : List Nat := (lift ++ two.flatMap s2) ++ threeIdx.flatMap s3
def smallWord : List Nat := result ++ pts.flatMap pair

theorem tag204 : test 204 [29,39,47,55,63,73] result=true := by decide +kernel
theorem blocked204 : balanced 204 result=true ∧ ¬ Made 204 result := excluded tag204

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::t => if x≤y then x::y::t else y::insertNat x t

def sortNat : List Nat → List Nat
  | [] => []
  | x::t => insertNat x (sortNat t)

theorem insPerm (x : Nat) (l : List Nat) : (insertNat x l).Perm (x::l) := by
  induction l with
  | nil => exact .refl _
  | cons y l ih =>
    unfold insertNat
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (.swap x y l)

theorem sortedPerm (l : List Nat) : (sortNat l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact (insPerm x (sortNat l)).trans (List.Perm.cons x ih)

theorem identity204 : large.Perm smallWord := by
  have he : (sortNat large == sortNat smallWord)=true := by decide +kernel
  have eq := beq_iff_eq.mp he
  have hp := sortedPerm large
  rw [eq] at hp
  exact hp.symm.trans (sortedPerm smallWord)

theorem addList {P : List Nat → Prop} {op : Nat → List Nat} {n : Nat}
    (step : ∀ v a, P v → 0<a → a<n → P (v++op a))
    (l : List Nat) (hl : l.all (fun i => 0<i && i<n)=true)
    (v : List Nat) (hv : P v) : P (v++l.flatMap op) := by
  induction l generalizing v with
  | nil => simpa using hv
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [List.flatMap_cons, ←List.append_assoc]
    exact ih hl.2 _ (step v a hv hl.1.1 hl.1.2)

theorem eraseList {P : List Nat → Prop}
    (step : ∀ v a, 0<a → a<204 → P (v++pair a) → P v)
    (l : List Nat) (hl : l.all (fun i => 0<i && i<204)=true)
    (v : List Nat) (hv : P (v++l.flatMap pair)) : P v := by
  induction l generalizing v with
  | nil => simpa using hv
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [List.flatMap_cons, ←List.append_assoc] at hv
    exact step v a hl.1.1 hl.1.2 (ih hl.2 _ hv)

theorem transfers (P : List Nat → Prop)
    (origin : P lift)
    (perm : ∀ v v', v.Perm v' → P v → P v')
    (twice : ∀ v a, P v → 0<a → a<102 → P (v++s2 a))
    (thrice : ∀ v a, P v → 0<a → a<68 → P (v++s3 a))
    (erase : ∀ v a, 0<a → a<204 → P (v++pair a) → P v) :
    P result ∧ balanced 204 result=true ∧ ¬ Made 204 result := by
  have a := addList twice two (by decide +kernel) lift origin
  have b := addList thrice threeIdx (by decide +kernel) _ a
  have c := perm _ _ identity204 b
  exact ⟨eraseList erase pts (by decide +kernel) result c, blocked204⟩

end CoinBridge
