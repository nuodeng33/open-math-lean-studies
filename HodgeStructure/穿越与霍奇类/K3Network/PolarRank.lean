import Mathlib.Data.Nat.Basic

/-! Adaptation of OcticRank's row-picking argument to rectangular matrices at 31. -/
namespace Polar

abbrev Row := List ℕ
abbrev Mat := List Row
def prime : ℕ := 31

def inner : Row → Row → ℕ
  | x::xs, y::ys => x*y + inner xs ys
  | _, _ => 0

def isRight (m n : Mat) (d : ℕ) : Bool :=
  m.length == d && n.length == d &&
  (m++n).all (fun row => row.length == m[0]!.length) &&
  m.zipIdx.all fun (x,i) => n.zipIdx.all fun (y,j) =>
    inner x y % prime == (if i == j then 1 else 0)

def coeff (x : Row) (j : ℕ) := (x[j]?).getD 0

def sumOn (m : Mat) (a : ℕ → ℕ) (g : Row → ℕ) (k : ℕ := 0) : ℕ :=
  ((m.zipIdx k).map fun (x,i) => a i * g x).sum

def Indep (m : Mat) (d : ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ j, sumOn m a (fun x => coeff x j) % prime = 0) →
    ∀ i, i < d → a i % prime = 0

theorem sum_split (m : Mat) (a : ℕ → ℕ) (f g : Row → ℕ) (z k : ℕ) :
    sumOn m a (fun x => z*f x + g x) k =
      z * sumOn m a f k + sumOn m a g k := by
  induction m generalizing k with
  | nil => simp [sumOn]
  | cons x xs ih =>
    simp only [sumOn, List.zipIdx_cons, List.map_cons, List.sum_cons] at *
    rw [ih (k+1), Nat.mul_add, Nat.mul_add z]
    ac_rfl

theorem dot_sum (m : Mat) (a : ℕ → ℕ)
    (hc : ∀ j, sumOn m a (fun x => coeff x j) % prime = 0)
    (y : Row) (j : ℕ) :
    sumOn m a (fun x => inner (x.drop j) y) % prime = 0 := by
  induction y generalizing j with
  | nil =>
    have hz (x : Row) : inner x [] = 0 := by cases x <;> rfl
    have hu (b : Mat) (k : ℕ) : sumOn b a (fun _ => 0) k = 0 := by
      induction b generalizing k with
      | nil => rfl
      | cons x xs h => simpa [sumOn] using h (k+1)
    simp only [hz]
    rw [hu]
    rfl
  | cons t ts ih =>
    have he (x : Row) :
        inner (x.drop j) (t::ts) = t * coeff x j + inner (x.drop (j+1)) ts := by
      have hr (b : Row) : inner b (t::ts) = t * coeff b 0 + inner (b.drop 1) ts := by
        cases b <;> simp [inner, coeff, Nat.mul_comm]
      rw [hr]
      simp [List.drop_drop, coeff]
    simp only [he]
    rw [sum_split m a (fun x => coeff x j) (fun x => inner (x.drop (j+1)) ts),
      Nat.add_mod, Nat.mul_mod, hc j, Nat.mul_zero, ih (j+1)]
    rfl

theorem pick_single (m : Mat) (a : ℕ → ℕ) (y : Row) (j k : ℕ)
    (he : ∀ x i, (x,i) ∈ m.zipIdx k →
      inner x y % prime = if i = j then 1 else 0) :
    sumOn m a (fun x => inner x y) k % prime =
      if k ≤ j ∧ j < k + m.length then a j % prime else 0 := by
  induction m generalizing k with
  | nil => simp [sumOn]; omega
  | cons x xs ih =>
    have hx := he x k (by simp)
    have ht := ih (k+1) (fun b i hb => he b i (by simp [hb]))
    simp only [sumOn, List.zipIdx_cons, List.map_cons, List.sum_cons] at ht ⊢
    rw [Nat.add_mod, Nat.mul_mod, hx, ht, List.length_cons]
    by_cases h : k = j
    · subst j
      have hk : ¬ k+1 ≤ k := by omega
      simp [hk]
    · have hiff : (k ≤ j ∧ j < k + (xs.length+1)) ↔
                  (k+1 ≤ j ∧ j < k+1 + xs.length) := by omega
      simp [h, hiff]
      split <;> simp

theorem independent {m n : Mat} {d : ℕ} (h : isRight m n d = true) : Indep m d := by
  simp only [isRight, Bool.and_eq_true, beq_iff_eq] at h
  intro a hc j hj
  have hm := h.1.1.1
  have hn := h.1.1.2
  have hy : j < n.length := hn.symm ▸ hj
  have hym : (n[j],j) ∈ n.zipIdx := by
    have hlen : j < (n.zipIdx).length := by simpa using hy
    have hmem := List.getElem_mem hlen
    rw [List.getElem_zipIdx, Nat.zero_add] at hmem
    exact hmem
  have he (x : Row) (i : ℕ) (hi : (x,i) ∈ m.zipIdx) :
      inner x n[j] % prime = if i = j then 1 else 0 := by
    have h1 := List.all_eq_true.mp h.2 (x,i) hi
    have h2 := List.all_eq_true.mp h1 (n[j],j) hym
    simpa using h2
  have hp := pick_single m a n[j] j 0 he
  have hz := dot_sum m a hc n[j] 0
  simp [hm,hj] at hp
  simp only [List.drop_zero] at hz
  exact hp.symm.trans hz

end Polar
