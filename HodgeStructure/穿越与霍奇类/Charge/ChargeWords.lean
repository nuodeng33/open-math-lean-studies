import ChargeJacobi
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Tree charges and a finite replacement argument. -/
namespace Charge
variable {A Y : Type*} [AddCommGroup A] [AddCommGroup Y]

def evaluate (D : Law A Y) : List A → Y
  | [] => 0
  | x :: xs => D.pair x xs.sum + evaluate D xs

def read (D : Law A Y) (xs : List A) : Ext D :=
  (xs.map (token D)).sum

variable (D : Law A Y)

theorem read_append (xs ys : List A) :
    read D (xs ++ ys) = read D xs + read D ys := by
  simp [read]

theorem telescope (xs : List A) :
    put D (evaluate D xs) = read D xs - token D xs.sum := by
  induction xs with
  | nil => simp [evaluate, read, token_zero]
  | cons a xs ih =>
    rw [evaluate, map_add, merge, ih]
    simp only [read, List.sum_cons, List.map_cons]
    abel

theorem join (xs ys : List A) :
    evaluate D (xs ++ ys) =
      evaluate D xs + evaluate D ys + D.pair xs.sum ys.sum := by
  apply faithful D
  rw [telescope, read_append, List.sum_append, map_add, map_add,
    telescope, telescope, merge]
  abel

theorem redistribute (xs ys : List A) (h : xs.Perm ys) :
    evaluate D xs = evaluate D ys := by
  apply faithful D
  rw [telescope, telescope, h.sum_eq]
  exact congrArg (· - token D ys.sum) (h.map (token D)).sum_eq

variable (J : Triangle A Y)

theorem reflect_word (xs : List A) :
    read (law J) (xs.map Neg.neg) = -read (law J) xs := by
  induction xs with
  | nil => simp [read]
  | cons x xs ih =>
    simp only [read, List.map_cons, List.sum_cons, signed] at ih ⊢
    rw [ih, neg_add]

theorem balanced (xs p : List A) (h : xs.Perm (p ++ p.map Neg.neg)) :
    read (law J) xs = 0 := by
  have he : read (law J) xs = read (law J) (p ++ p.map Neg.neg) :=
    (h.map _).sum_eq
  rw [he, read_append, reflect_word, add_neg_cancel]

theorem flatten (xs : List (List A)) :
    evaluate D xs.flatten = (xs.map (evaluate D)).sum + evaluate D (xs.map List.sum) := by
  induction xs with
  | nil => simp [evaluate]
  | cons x xs ih =>
    have hsum : xs.flatten.sum = (xs.map List.sum).sum := by
      clear ih
      induction xs with
      | nil => simp
      | cons y ys hy => simp only [List.flatten_cons,List.sum_append,List.map_cons,
          List.sum_cons] at *; rw [hy]
    rw [List.flatten_cons, join, ih, hsum]
    simp only [List.map_cons, List.sum_cons, evaluate]
    abel

/-- Remove the auxiliary curve of each block, then use its two replacement
labels. The residual word can contain any number of original coordinates. -/
theorem substitute (xs z : List A) :
    evaluate (law J) ((xs.map (fun a => [-a,a+a])).flatten ++ z) =
      -(xs.map (fun a => J.v a a)).sum + evaluate (law J) (xs ++ z) := by
  have he : ∀ a : A, evaluate (law J) [-a,a+a] = -J.v a a := by
    intro a
    simp only [evaluate, List.sum_cons, List.sum_nil, add_zero]
    change J.v (-a) (a+a) + J.v (a+a) 0 = _
    rw [J.null, add_zero, ← J.dual, J.rotate (-a) (-a), neg_add, neg_neg]
  have hc : ((xs.map (fun a => [-a,a+a])).flatten).sum = xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.flatten_cons, List.sum_append, ih, List.sum_cons]
      simp [← add_assoc]
  rw [join, hc, flatten, join (law J) xs z, List.map_map, List.map_map]
  have e : (List.sum ∘ (fun a : A => [-a,a+a])) = id := by
    ext a
    simp [← add_assoc]
  have v : (evaluate (law J) ∘ (fun a : A => [-a,a+a])) = fun a => -J.v a a := funext he
  rw [v, e, List.map_id]
  have hn : (xs.map (fun a => -J.v a a)).sum = -(xs.map (fun a => J.v a a)).sum := by
    clear hc
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]
  rw [hn]
  abel

theorem zero_for_balanced (xs p : List A) (h : xs.Perm (p ++ p.map Neg.neg)) :
    evaluate (law J) xs = 0 := by
  have hs : xs.sum = 0 := by
    rw [h.sum_eq, List.sum_append]
    have hneg : ∀ q : List A, (q.map Neg.neg).sum = -q.sum := by
      intro q
      induction q with
      | nil => simp
      | cons x q ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]
    rw [hneg, add_neg_cancel]
  apply faithful (law J)
  rw [telescope, balanced J _ p h, hs, token_zero, sub_zero, map_zero]

theorem replace_all (xs z p : List A)
    (h : ((xs.map (fun a => [-a,a+a])).flatten ++ z).Perm (p ++ p.map Neg.neg)) :
    evaluate (law J) (xs ++ z) = (xs.map (fun a => J.v a a)).sum := by
  have eq := zero_for_balanced J _ p h
  rw [substitute, neg_add_eq_zero] at eq
  exact eq.symm

end Charge
