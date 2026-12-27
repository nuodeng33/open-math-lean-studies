module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.MinMax

/-! Ordered path products. An upward path may be shortened by uncrossing a
    later return across its first edge and deleting the resulting excursion. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC.Cycle

variable {ι : Type*}

/-- Product along the path from `s` to `t` with intermediate vertices `l`. -/
def cost (C : ι → ι → ℝ) (s : ι) (l : List ι) (t : ι) : ℝ :=
  match l with
  | [] => C s t
  | a :: r => C s a * cost C a r t

variable {C : ι → ι → ℝ}

@[simp] theorem cost_nil (C : ι → ι → ℝ) (s t : ι) : cost C s [] t = C s t := rfl

theorem cost_cons (C : ι → ι → ℝ) (s a : ι) (l : List ι) (t : ι) :
    cost C s (a :: l) t = C s a * cost C a l t := rfl

theorem cost_append (C : ι → ι → ℝ) (s : ι) (p : List ι) (a : ι) (q : List ι) (t : ι) :
    cost C s (p ++ a :: q) t = cost C s p a * cost C a q t := by
  induction p generalizing s with
  | nil => rfl
  | cons b p ih => rw [List.cons_append, cost_cons, ih, cost_cons, mul_assoc]

theorem cost_pos (hp : ∀ i j, 0 < C i j) (s : ι) (p : List ι) (t : ι) :
    0 < cost C s p t := by
  induction p generalizing s with
  | nil => exact hp s t
  | cons b p ih => exact mul_pos (hp s b) (ih b)

theorem cost_reverse (C : ι → ι → ℝ) (s : ι) (p : List ι) (t : ι) :
    cost (fun i j => C j i) s p t = cost C t p.reverse s := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih => rw [cost_cons, ih, List.reverse_cons, cost_append, cost_nil, mul_comm]

/-- A closed path may be rotated to put a minimal vertex first. -/
theorem rotate_min [LinearOrder ι] (C : ι → ι → ℝ) (s : ι) (l : List ι) :
    ∃ a r, r.length = l.length ∧ (∀ v ∈ r, a ≤ v) ∧ cost C a r a = cost C s l s := by
  let a := (s :: l).min (by simp)
  have low : ∀ v ∈ s :: l, a ≤ v := fun _ hv => List.min_le_of_mem hv
  have ha : a ∈ s :: l := List.min_mem (by simp)
  rcases List.mem_cons.mp ha with he | hm
  · exact ⟨s, l, rfl, fun v hv => he ▸ low v (List.mem_cons_of_mem _ hv), rfl⟩
  · obtain ⟨p, q, hl⟩ := List.append_of_mem hm
    refine ⟨a, q ++ s :: p, ?_, ?_, ?_⟩
    · rw [hl, List.length_append, List.length_append, List.length_cons, List.length_cons]
      omega
    · intro v hv
      apply low v
      rw [hl]
      simp only [List.mem_cons, List.mem_append] at hv ⊢
      rcases hv with h | h | h
      · exact .inr (.inr (.inr h))
      · exact .inl h
      · exact .inr (.inl h)
    · rw [hl, cost_append, cost_append, mul_comm]

variable [LinearOrder ι]

/-- Evidence that some strictly rising path from `s` to `t` costs at most `z`. -/
inductive Rise (C : ι → ι → ℝ) : ι → ι → ℝ → Prop where
  | edge {s t : ι} (hst : s < t) : Rise C s t (C s t)
  | cons {s a t : ι} {z : ℝ} (hsa : s < a) (tail : Rise C a t z) : Rise C s t (C s a * z)
  | mono {s t : ι} {z w : ℝ} (path : Rise C s t z) (hle : z ≤ w) : Rise C s t w

theorem Rise.lt {s t : ι} {z : ℝ} (h : Rise C s t z) : s < t := by
  induction h with
  | edge h => exact h
  | cons h _ ih => exact lt_trans h ih
  | mono _ _ ih => exact ih

/-- The last vertex strictly below a cut is followed by a vertex at or above it. -/
private theorem last_below {a t : ι} (hat : a ≤ t) (l : List ι)
    (hex : ∃ u ∈ l, u < a) :
    ∃ p u r, l = p ++ u :: r ∧ u < a ∧ a ≤ r.headD t := by
  induction l with
  | nil => simp at hex
  | cons b l ih =>
    by_cases h : ∃ u ∈ l, u < a
    · obtain ⟨p, u, r, he, hu, hr⟩ := ih h
      exact ⟨b :: p, u, r, by rw [he, List.cons_append], hu, hr⟩
    obtain ⟨u, hu, hua⟩ := hex
    rcases List.mem_cons.mp hu with rfl | hm
    · refine ⟨[], u, l, rfl, hua, ?_⟩
      cases l with
      | nil => exact hat
      | cons c l => exact le_of_not_gt (fun hc => h ⟨c, List.mem_cons_self, hc⟩)
    · exact (h ⟨u, hm, hua⟩).elim

/-- The upward four-point comparison, stable under equality of the outer pairs. -/
def Ordered (C : ι → ι → ℝ) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → C a d * C b c ≤ C a c * C b d

private theorem Ordered.weak (ho : Ordered C) {s u a v : ι}
    (hsu : s ≤ u) (hua : u < a) (hav : a ≤ v) :
    C s v * C u a ≤ C s a * C u v := by
  rcases hsu.eq_or_lt with rfl | hsu
  · rw [mul_comm]
  rcases hav.eq_or_lt with rfl | hav
  · exact le_rfl
  exact ho s u a v hsu hua hav

private theorem uncross_tail (hp : ∀ i j, 0 < C i j) (ho : Ordered C)
    {s u a t : ι} (r : List ι) (hsu : s ≤ u) (hua : u < a) (hav : a ≤ r.headD t) :
    cost C s r t * C u a ≤ C s a * cost C u r t := by
  cases r with
  | nil => exact ho.weak hsu hua hav
  | cons v r =>
    have hw : C s v * C u a ≤ C s a * C u v := ho.weak hsu hua hav
    rw [cost_cons, cost_cons, mul_right_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (cost_pos hp _ _ _).le

private theorem shortcut (hp : ∀ i j, 0 < C i j) (ho : Ordered C)
    {s u a t : ι} (p r : List ι) (hsu : s ≤ u) (hua : u < a) (hav : a ≤ r.headD t)
    (hloop : 1 ≤ cost C a (p ++ [u]) a) :
    cost C s r t ≤ cost C s (a :: (p ++ u :: r)) t := by
  have hu := uncross_tail hp ho r hsu hua hav
  calc
    cost C s r t ≤ cost C s r t * cost C a (p ++ [u]) a :=
      le_mul_of_one_le_right (cost_pos hp _ _ _).le hloop
    _ = cost C s r t * C u a * cost C a p u := by
      rw [cost_append, cost_nil, mul_comm (cost C a p u), mul_assoc]
    _ ≤ C s a * cost C u r t * cost C a p u :=
      mul_le_mul_of_nonneg_right hu (cost_pos hp _ _ _).le
    _ = cost C s (a :: (p ++ u :: r)) t := by
      rw [cost_cons, cost_append, mul_assoc, mul_comm (cost C a p u)]

/-- Given the shorter closed path bounds, every path inside its endpoint interval
    has a rising path of no greater cost. Vertices may repeat. -/
theorem compress (hp : ∀ i j, 0 < C i j) (hd : ∀ i, C i i = 1) (ho : Ordered C)
    (n : ℕ) (hc : ∀ i (p : List ι), p.length < n → 1 ≤ cost C i p i)
    {s t : ι} (hst : s < t) (l : List ι) (hlen : l.length ≤ n)
    (hb : ∀ v ∈ l, s ≤ v ∧ v ≤ t) :
    Rise C s t (cost C s l t) := by
  induction n generalizing s l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    rw [he]
    exact .edge hst
  | succ n ih =>
    have hsmall : ∀ i (p : List ι), p.length < n → 1 ≤ cost C i p i :=
      fun i p h => hc i p (Nat.lt_succ_of_lt h)
    cases l with
    | nil => exact .edge hst
    | cons a q =>
      have hq : q.length ≤ n := Nat.le_of_succ_le_succ hlen
      obtain ⟨hsa, hat⟩ := hb a List.mem_cons_self
      have hsub : ∀ v ∈ q, s ≤ v ∧ v ≤ t :=
        fun v hv => hb v (List.mem_cons_of_mem _ hv)
      rcases hsa.eq_or_lt with rfl | hsa
      · rw [cost_cons, hd, one_mul]
        exact ih hsmall hst q hq hsub
      rcases hat.eq_or_lt with rfl | hat
      · rw [cost_cons]
        exact (Rise.edge hsa).mono
          (le_mul_of_one_le_right (hp _ _).le (hc _ q (Nat.lt_succ_of_le hq)))
      by_cases hex : ∃ u ∈ q, u < a
      · obtain ⟨p, u, r, he, hua, hr⟩ := last_below hat.le q hex
        subst q
        have hl : r.length ≤ n := by
          rw [List.length_append, List.length_cons] at hq
          omega
        have hlo : (p ++ [u]).length < n + 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hq ⊢
          omega
        have hsu := (hsub u List.mem_append_cons_self).1
        exact (ih hsmall hst r hl (fun v hv =>
          hsub v (List.mem_append_right _ (List.mem_cons_of_mem _ hv)))).mono
          (shortcut hp ho p r hsu hua hr (hc _ _ hlo))
      · exact .cons hsa (ih hsmall hat q hq (fun v hv =>
          ⟨le_of_not_gt (fun h => hex ⟨v, hv, h⟩), (hsub v hv).2⟩))

end PolygonXC.Cycle
