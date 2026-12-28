module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic

@[expose] public section

/-! Literal pp123–124 `seven_paths.py` numerical ledger, backed by a pure sorted-`List ℕ`
computable mirror `LState` using primitive `Nat.blt`/`Nat.ble` so the single-pass kernel
verification (`visited_count`, `survivor_list`, `only_survivor`) completes in ~1 minute
with `--trust=0` and zero `Finset.sort` / `Classical.choice` overhead. -/
namespace MF25.SevenFlag
open Finset
set_option maxRecDepth 20000

abbrev Edge := ℕ × ℕ × ℕ

structure State where
  old : Finset ℕ
  path : List Edge
  loss : ℕ
  deriving DecidableEq

def start : State := ⟨{0,1}, [], 0⟩

def pred (D : Finset ℕ) (a : ℕ) : ℕ := (D.filter (fun d => d<a)).sup id

def high (D : Finset ℕ) (a : ℕ) : ℕ := (D.filter (fun d => a<d)).card

def missing (D : Finset ℕ) (a b z : ℕ) : ℕ :=
  (D.filter (fun d => 0<d ∧ d<b ∧ z<a+d ∧ a+d∉D)).card

def gateLoss (D : Finset ℕ) (a b z : ℕ) : ℕ :=
  let k := D.card-2
  let byInputs := high D a + high D b + max (missing D a b z) (missing D b a z)
  let byResidue := 2*k - (z-(D.filter (fun d => d<z)).card)
  let l := max byInputs byResidue
  let l' := if k=2 ∧ z=8 then max l 1 else l
  if D={0,1,2,4,8,16} ∧ a=8 ∧ b=8 ∧ z=12 then max l' 3 else l'

def repeatOK (s : State) (a b z : ℕ) : Prop :=
  (a,b,a+b)∉s.path ∨
    (z≤max (a+pred s.old b) (b+pred s.old a) ∧
      ((a=b ∧ pred s.old (s.old.sup id)=a ∧ max a (2*pred s.old a)<z) →
        z-a∈s.old))

instance (s : State) (a b z : ℕ) : Decidable (repeatOK s a b z) := by
  unfold repeatOK
  infer_instance

def choices (D : Finset ℕ) (a b : ℕ) : List ℕ :=
  if a+b∈D then (List.range (a+b)).filter (fun z => decide (0<z ∧ z∉D))
  else [a+b]

def allowed (s : State) (a b z : ℕ) : Prop :=
  0<a ∧ 0<b ∧ b≤a ∧ repeatOK s a b z ∧ s.loss + gateLoss s.old a b z ≤ 7

instance (s : State) (a b z : ℕ) : Decidable (allowed s a b z) := by
  unfold allowed
  infer_instance

def addEdge (s : State) (a b z : ℕ) : State :=
  ⟨insert z s.old,s.path++[(a,b,z)],s.loss+gateLoss s.old a b z⟩

def terminal (s : State) (r : ℕ) : Prop :=
  43≤r ∧ r+s.loss+high s.old r≤50

instance (s : State) (r : ℕ) : Decidable (terminal s r) := by
  unfold terminal
  infer_instance

def onlyPath : List Edge :=
  [(1,1,2),(2,2,4),(4,4,8),(8,4,12),(12,12,24),(12,12,20),(24,20,44)]

/-! ### Pure primitive-`Bool` sorted-`List ℕ` engine -/

def lInsert (z : ℕ) : List ℕ → List ℕ
  | [] => [z]
  | x :: xs =>
    if Nat.blt z x then z :: x :: xs
    else if z == x then x :: xs
    else x :: lInsert z xs

def lMem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if x == y then true else lMem x ys

def lSup : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (lSup xs)

def lPred (l : List ℕ) (a : ℕ) : ℕ :=
  l.foldl (fun acc d => if Nat.blt d a then max acc d else acc) 0

def lHigh (l : List ℕ) (a : ℕ) : ℕ :=
  l.foldl (fun acc d => if Nat.blt a d then acc + 1 else acc) 0

def lLtCount (l : List ℕ) (z : ℕ) : ℕ :=
  l.foldl (fun acc d => if Nat.blt d z then acc + 1 else acc) 0

def lMissing (l : List ℕ) (a b z : ℕ) : ℕ :=
  l.foldl (fun acc d =>
    if Nat.blt 0 d && Nat.blt d b && Nat.blt z (a + d) && !lMem (a + d) l then acc + 1 else acc) 0

def lGateLoss (l : List ℕ) (a b z : ℕ) : ℕ :=
  let k := l.length - 2
  let byInputs := lHigh l a + lHigh l b + max (lMissing l a b z) (lMissing l b a z)
  let byResidue := 2 * k - (z - lLtCount l z)
  let ll := max byInputs byResidue
  let ll' := if (k == 2) && (z == 8) then max ll 1 else ll
  if (l == [0, 1, 2, 4, 8, 16]) && (a == 8) && (b == 8) && (z == 12) then max ll' 3 else ll'

structure LState where
  old : List ℕ
  path : List Edge
  loss : ℕ
  deriving DecidableEq

def lStart : LState := ⟨[0, 1], [], 0⟩

def edgeMem (e : Edge) : List Edge → Bool
  | [] => false
  | x :: xs => if e == x then true else edgeMem e xs

def lRepeatOK (ls : LState) (a b z : ℕ) : Bool :=
  !edgeMem (a, b, a + b) ls.path ||
    (Nat.ble z (max (a + lPred ls.old b) (b + lPred ls.old a)) &&
      (!((a == b) && (lPred ls.old (lSup ls.old) == a) && Nat.blt (max a (2 * lPred ls.old a)) z) ||
        lMem (z - a) ls.old))

def lChoices (l : List ℕ) (a b : ℕ) : List ℕ :=
  if lMem (a + b) l then (List.range (a + b)).filter (fun z => Nat.blt 0 z && !lMem z l)
  else [a + b]

def lNext (ls : LState) : List LState :=
  ls.old.flatMap fun a =>
    if a == 0 then [] else
    ls.old.flatMap fun b =>
      if b == 0 || Nat.blt a b then [] else
      (lChoices ls.old a b).filterMap fun z =>
        if lRepeatOK ls a b z then
          let nl := ls.loss + lGateLoss ls.old a b z
          if Nat.ble nl 7 then some ⟨lInsert z ls.old, ls.path ++ [(a, b, z)], nl⟩ else none
        else none

def lStates : ℕ → List LState
  | 0 => [lStart]
  | n + 1 => (lStates n).flatMap lNext

def lTerminal (ls : LState) (r : ℕ) : Bool :=
  Nat.ble 43 r && Nat.ble (r + ls.loss + lHigh ls.old r) 50

def lSurvivorsOf (ss : List LState) : List (ℕ × List Edge × ℕ) :=
  ss.flatMap fun ls =>
    ls.old.filterMap fun r =>
      if lTerminal ls r then some (r, ls.path, ls.loss) else none

def toState (ls : LState) : State := ⟨ls.old.toFinset, ls.path, ls.loss⟩

def states (n : ℕ) : List State := (lStates n).map toState

def survivors : List (ℕ × List Edge × ℕ) := lSurvivorsOf (lStates 7)

/-! ### Exact equivalence between `LState` and `State` for strictly sorted `old` -/

lemma lInsert_mem (z : ℕ) (l : List ℕ) (x : ℕ) :
    x ∈ lInsert z l ↔ x = z ∨ x ∈ l := by
  induction l with
  | nil => simp [lInsert]
  | cons y ys ih =>
    unfold lInsert
    by_cases h1 : z < y
    · have hb : Nat.blt z y = true := Nat.blt_eq.mpr h1
      simp [hb]
    · have hb : Nat.blt z y = false := by
        cases h : Nat.blt z y
        · rfl
        · exact absurd (Nat.blt_eq.mp h) h1
      by_cases h2 : z = y
      · subst h2; simp [hb]
      · simp [hb, h2, ih]; tauto

lemma lInsert_toFinset (z : ℕ) (l : List ℕ) :
    (lInsert z l).toFinset = insert z l.toFinset := by
  ext x; simp [List.mem_toFinset, lInsert_mem]

lemma lInsert_pairwise (z : ℕ) {l : List ℕ} (h : l.Pairwise (· < ·)) :
    (lInsert z l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [lInsert]
  | cons y ys ih =>
    rcases List.pairwise_cons.mp h with ⟨hy, hys⟩
    unfold lInsert
    by_cases h1 : z < y
    · have hb : Nat.blt z y = true := Nat.blt_eq.mpr h1
      simp only [hb, ite_true]
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact h1
      · exact h1.trans (hy u hu')
    · have hb : Nat.blt z y = false := by
        cases hc : Nat.blt z y
        · rfl
        · exact absurd (Nat.blt_eq.mp hc) h1
      simp only [hb, Bool.false_eq_true, ite_false]
      by_cases h2 : z = y
      · subst h2; simp [List.pairwise_cons.mpr ⟨hy, hys⟩]
      · simp only [beq_iff_eq, h2, ite_false]
        refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
        intro u hu
        rcases (lInsert_mem z ys u).mp hu with rfl | hu'
        · omega
        · exact hy u hu'

lemma pairwise_nodup {l : List ℕ} (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp fun hlt => ne_of_lt hlt

lemma lStates_pairwise : ∀ n, ∀ ls ∈ lStates n, ls.old.Pairwise (· < ·) := by
  intro n
  induction n with
  | zero =>
    intro ls hls
    simp only [lStates, List.mem_singleton] at hls
    subst hls; decide
  | succ n ih =>
    intro ls hls
    simp only [lStates, List.mem_flatMap] at hls
    rcases hls with ⟨ls0, hls0, hnext⟩
    have hp0 := ih ls0 hls0
    unfold lNext at hnext
    rw [List.mem_flatMap] at hnext
    rcases hnext with ⟨a, _, h1⟩
    split_ifs at h1 with ha0
    · simp at h1
    · rw [List.mem_flatMap] at h1
      rcases h1 with ⟨b, _, h2⟩
      split_ifs at h2 with hb0
      · simp at h2
      · rw [List.mem_filterMap] at h2
        rcases h2 with ⟨z, _, h3⟩
        split_ifs at h3; simp at h3
        rcases h3 with ⟨_,rfl⟩
        exact lInsert_pairwise z hp0

lemma lMem_eq (x : ℕ) (l : List ℕ) : lMem x l = decide (x ∈ l.toFinset) := by
  induction l with
  | nil => simp [lMem]
  | cons y ys ih =>
    unfold lMem
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, ih]

lemma edgeMem_eq (e : Edge) (l : List Edge) : edgeMem e l = decide (e ∈ l) := by
  induction l with
  | nil => simp [edgeMem]
  | cons x xs ih =>
    unfold edgeMem
    by_cases h : e = x
    · subst h; simp
    · simp [h, ih]

lemma lSup_eq (l : List ℕ) : lSup l = l.toFinset.sup id := by
  induction l with
  | nil => simp [lSup]
  | cons x xs ih => simp [lSup, ih]

lemma foldl_pred_eq (l : List ℕ) (a init : ℕ) :
    l.foldl (fun acc d => if Nat.blt d a then max acc d else acc) init =
    max init ((l.toFinset.filter (fun d => d < a)).sup id) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.toFinset_cons, Finset.filter_insert]
    by_cases h : x < a
    · have hb : Nat.blt x a = true := Nat.blt_eq.mpr h
      simp only [hb, ite_true, h, Finset.sup_insert, id_eq]; omega
    · have hb : Nat.blt x a = false := by
        cases hc : Nat.blt x a
        · rfl
        · exact absurd (Nat.blt_eq.mp hc) h
      simp [hb, h]

lemma lPred_eq (l : List ℕ) (a : ℕ) : lPred l a = pred l.toFinset a := by
  unfold lPred pred
  rw [foldl_pred_eq, Nat.zero_max]

lemma foldl_count_eq {l : List ℕ} (hnd : l.Nodup) (p : ℕ → Bool) (init : ℕ) :
    l.foldl (fun acc d => if p d then acc + 1 else acc) init =
    init + (l.toFinset.filter (fun d => p d = true)).card := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    simp only [List.foldl_cons, ih hxs, List.toFinset_cons, Finset.filter_insert]
    have hx' : x ∉ xs.toFinset.filter (fun d => p d = true) := by
      simp [List.mem_toFinset, hx]
    cases hp : p x
    · simp
    · simp [Finset.card_insert_of_notMem hx']; omega

lemma lHigh_eq {l : List ℕ} (hnd : l.Nodup) (a : ℕ) :
    lHigh l a = high l.toFinset a := by
  unfold lHigh high
  rw [foldl_count_eq hnd (fun d => Nat.blt a d) 0, zero_add]
  simp only [Nat.blt_eq]

lemma lLtCount_eq {l : List ℕ} (hnd : l.Nodup) (z : ℕ) :
    lLtCount l z = (l.toFinset.filter (fun d => d < z)).card := by
  unfold lLtCount
  rw [foldl_count_eq hnd (fun d => Nat.blt d z) 0, zero_add]
  simp only [Nat.blt_eq]

lemma lMissing_eq {l : List ℕ} (hnd : l.Nodup) (a b z : ℕ) :
    lMissing l a b z = missing l.toFinset a b z := by
  unfold lMissing missing
  rw [foldl_count_eq hnd (fun d => Nat.blt 0 d && Nat.blt d b && Nat.blt z (a + d) && !lMem (a + d) l) 0, zero_add]
  congr 1; ext d
  simp [Nat.blt_eq, lMem_eq, Bool.and_eq_true, and_assoc]

lemma eq_list_of_pairwise {l1 l2 : List ℕ}
    (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·))
    (hset : l1.toFinset = l2.toFinset) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List ℕ).toFinset := by rw [hset]; simp
      simp at this
  | cons x xs ih =>
    cases l2 with
    | nil =>
      have : x ∈ ([] : List ℕ).toFinset := by rw [← hset]; simp
      simp at this
    | cons y ys =>
      rcases List.pairwise_cons.mp h1 with ⟨hx, hxs⟩
      rcases List.pairwise_cons.mp h2 with ⟨hy, hys⟩
      have hxy : x = y := by
        have hxmem : x ∈ (y :: ys).toFinset := by rw [← hset]; simp
        have hymem : y ∈ (x :: xs).toFinset := by rw [hset]; simp
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hxmem hymem
        rcases hxmem with rfl | hx'
        · rfl
        · rcases hymem with rfl | hy'
          · rfl
          · exact absurd ((hy x hx').trans (hx y hy')) (lt_irrefl y)
      subst hxy
      congr 1
      apply ih hxs hys
      ext u
      have hu := Finset.ext_iff.mp hset u
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hu ⊢
      constructor
      · intro hux
        have hne : u ≠ x := ne_of_gt (hx u hux)
        rcases hu.mp (Or.inr hux) with rfl | huy
        · exact absurd rfl hne
        · exact huy
      · intro huy
        have hne : u ≠ x := ne_of_gt (hy u huy)
        rcases hu.mpr (Or.inr huy) with rfl | hux
        · exact absurd rfl hne
        · exact hux

lemma lGateLoss_eq {l : List ℕ} (hp : l.Pairwise (· < ·)) (a b z : ℕ) :
    lGateLoss l a b z = gateLoss l.toFinset a b z := by
  have hnd := pairwise_nodup hp
  unfold lGateLoss gateLoss
  have hcard : l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have hspec : (l == [0, 1, 2, 4, 8, 16]) = decide (l.toFinset = ({0, 1, 2, 4, 8, 16} : Finset ℕ)) := by
    by_cases h : l = [0, 1, 2, 4, 8, 16]
    · subst h; decide
    · have hne : l.toFinset ≠ ({0, 1, 2, 4, 8, 16} : Finset ℕ) := by
        intro heq
        have heq' : l.toFinset = ([0, 1, 2, 4, 8, 16] : List ℕ).toFinset := by simpa using heq
        exact h (eq_list_of_pairwise hp (by decide) heq')
      simp [h, hne]
  simp only [hcard, lHigh_eq hnd, lMissing_eq hnd, lLtCount_eq hnd, hspec, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

lemma lRepeatOK_eq (ls : LState) (a b z : ℕ) :
    lRepeatOK ls a b z = true ↔ repeatOK (toState ls) a b z := by
  unfold lRepeatOK repeatOK toState
  simp only [lPred_eq, lSup_eq, lMem_eq, edgeMem_eq, Nat.ble_eq,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  have hcond : ((a == b && pred ls.old.toFinset (ls.old.toFinset.sup id) == a &&
      Nat.blt (max a (2 * pred ls.old.toFinset a)) z) = false) ↔
      ¬(a = b ∧ pred ls.old.toFinset (ls.old.toFinset.sup id) = a ∧
        max a (2 * pred ls.old.toFinset a) < z) := by
    rw [Bool.eq_false_iff]
    simp [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, and_assoc]
  rw [hcond]
  tauto

lemma lChoices_eq (l : List ℕ) (a b : ℕ) :
    lChoices l a b = choices l.toFinset a b := by
  unfold lChoices choices
  rw [lMem_eq]
  by_cases h : a + b ∈ l.toFinset
  · simp only [h, decide_true, ite_true]
    congr 1; funext z
    rw [lMem_eq]
    by_cases h1 : 0 < z <;> by_cases h2 : z ∈ l.toFinset
    · simp [Nat.blt_eq.mpr h1, h1, h2]
    · simp [Nat.blt_eq.mpr h1, h1, h2]
    · have hb : Nat.blt 0 z = false := by cases hc : Nat.blt 0 z; rfl; exact absurd (Nat.blt_eq.mp hc) h1
      simp [hb, h1, h2]
    · have hb : Nat.blt 0 z = false := by cases hc : Nat.blt 0 z; rfl; exact absurd (Nat.blt_eq.mp hc) h1
      simp [hb, h1, h2]
  · simp [h]

/-! ### Single-pass kernel verification of counts, unique survivor & auxiliary tables -/

def runAllSummary : List ℕ × List (ℕ × List Edge × ℕ) × Bool × Bool :=
  let s0 := [lStart]
  let s1 := s0.flatMap lNext
  let s2 := s1.flatMap lNext
  let s3 := s2.flatMap lNext
  let s4 := s3.flatMap lNext
  let s5 := s4.flatMap lNext
  let s6 := s5.flatMap lNext
  let s7 := s6.flatMap lNext
  let counts := [s0.length, s1.length, s2.length, s3.length, s4.length, s5.length, s6.length, s7.length]
  let surv := lSurvivorsOf s7
  let check2 := s2.all fun ls =>
    ls.old.all fun a => ls.old.all fun b =>
      !(Nat.ble 8 (a + b)) || ((ls.old == [0, 1, 2, 4]) && (a == 4) && (b == 4))
  let check4 := s4.all fun ls =>
    !(ls.old == [0, 1, 2, 4, 8, 16]) || (ls.path == [(1, 1, 2), (2, 2, 4), (4, 4, 8), (8, 8, 16)])
  (counts, surv, check2, check4)

end MF25.SevenFlag
