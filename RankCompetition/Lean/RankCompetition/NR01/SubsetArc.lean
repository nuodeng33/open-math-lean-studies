module

public import RankCompetition.NR01.SubsetBound

/-!
A reflection acting on a prescribed column block and *all* rows.
The phases of the rows can be arbitrary. In particular successive
reflections do not need a common grid of row indices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Module Finset
open scoped Classical
namespace RankCompetition.NR01.Restriction
open RankCompetition.NR01.Odd

variable {I : Type*} {n k r : ℕ}

def arc (n k : ℕ) (x : I → ℝ) (i : I) (j : Fin k) :=
  cos (theta n) - cos (x i - 2 * j.val * theta n)

def midAngle (n k : ℕ) := ((k:ℝ) - 1) * theta n

def mirror (c x : ℝ) := if sin (x-c) ≤ 0 then x else 2*c-x

def first (j : Fin k) : Fin ((k+1)/2) := ⟨min j.val (k-1-j.val),by omega⟩

def angle (n : ℕ) (j : Fin k) := midAngle n k - 2*(first j).val * theta n

theorem sine_nonneg (hn : 0 < n) (hk : k ≤ n) (j : Fin k) :
    0 ≤ sin (angle n j) := by
  have h : 2*(first j).val + 1 ≤ k := by unfold first; simp only; omega
  have h' : 2*((first j).val : ℝ)+1 ≤ k := by exact_mod_cast h
  rw [angle,midAngle,← sub_mul]
  have ht := positive_step hn
  apply sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg (by linarith) ht.le
  · apply le_trans _ (full_turn hn).le
    apply mul_le_mul_of_nonneg_right _ ht.le
    linarith [(Nat.cast_le (α:=ℝ)).mpr hk, Nat.cast_nonneg (α:=ℝ) (first j).val]

private theorem trig (x c s : ℝ) (b : Prop) [Decidable b] :
    -cos (x - c + if b then s else -s) =
    2 * max (sin (x-c)) 0 * (if b then sin s else 0) +
    (2 * max (-sin (x-c)) 0 * (if b then 0 else sin s) +
      -cos (mirror c x - c + s)) := by
  unfold mirror
  by_cases h : sin (x-c) ≤ 0
  · rw [ite_eq_left h,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    by_cases hb : b <;> simp [hb,cos_add]
    ring
  · have hp := (lt_of_not_ge h).le
    rw [ite_eq_right h,show 2*c-x-c = -(x-c) by ring,
      max_eq_left hp,max_eq_right (neg_nonpos.mpr hp),cos_add (-(x-c)) s,cos_neg,sin_neg]
    by_cases hb : b <;> simp [hb,cos_add]
    ring

private theorem split_entry (x : I → ℝ) (i : I) (j : Fin k) :
    arc n k x i j =
    2 * max (sin (x i - midAngle n k)) 0 *
      (if j.val ≤ k-1-j.val then sin (angle n j) else 0) +
    (2 * max (-sin (x i - midAngle n k)) 0 *
      (if j.val ≤ k-1-j.val then 0 else sin (angle n j)) +
      arc n ((k+1)/2) (mirror (midAngle n k) ∘ x) i (first j)) := by
  let c := midAngle n k
  have he : x i - 2 * j.val * theta n = x i - c +
      if j.val ≤ k-1-j.val then angle n j else -angle n j := by
    unfold angle first c midAngle
    simp only
    split
    next h => rw [min_eq_left h];ring
    next h =>
      rw [min_eq_right (not_le.mp h).le,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      ring
  have he' : mirror c (x i) - 2*(first j).val * theta n =
      mirror c (x i) - c + angle n j := by unfold angle c;ring
  simp only [arc,Function.comp_apply]
  rw [he,he']
  linear_combination trig (x i) c (angle n j) (j.val ≤ k-1-j.val)

private theorem fold_nonneg {x : I → ℝ} (h : ∀ i j, 0 ≤ arc n k x i j) :
    ∀ i j, 0 ≤ arc n ((k+1)/2) (mirror (midAngle n k) ∘ x) i j := by
  intro i j
  simp only [arc,Function.comp_apply,mirror]
  split
  · exact h i ⟨j.val,by omega⟩
  · let l : Fin k := ⟨k-1-j.val,by omega⟩
    have he : 2 * midAngle n k - x i - 2 * (j.val:ℝ) * theta n =
        -(x i - 2 * (l.val:ℝ) * theta n) := by
      have hj := j.isLt
      simp only [l,midAngle]
      rw [Nat.cast_sub (show j.val ≤ k-1 by omega),Nat.cast_sub (show 1 ≤ k by omega)]
      push_cast
      ring
    rw [he,cos_neg]
    exact h i l

private theorem extend {x : I → ℝ} (hn : 0 < n) (hk : k ≤ n)
    (hf : Factors (arc n ((k+1)/2) (mirror (midAngle n k) ∘ x)) r) :
    Factors (arc n k x) (r+2) := by
  let c := midAngle n k
  let A (i : I) (j : Fin k) := arc n ((k+1)/2) (mirror c ∘ x) i (first j)
  let B (i : I) (j : Fin k) :=
    2 * max (-sin (x i - c)) 0 * (if j.val ≤ k-1-j.val then 0 else sin (angle n j)) + A i j
  have ha : Factors A r := by
    obtain ⟨u,v,hu,hv,he⟩ := hf
    exact ⟨u, fun k j => v k (first j), hu,fun k j => hv k _, fun i j => he i _⟩
  have hb : Factors B (r+1) :=
    ha.prepend (fun i => 2 * max (-sin (x i - c)) 0)
      (fun j => if j.val ≤ k-1-j.val then 0 else sin (angle n j))
      (fun _ => mul_nonneg zero_le_two (le_max_right ..))
      (fun j => by split; exact le_rfl; exact sine_nonneg hn hk j)
      (fun _ _ => rfl)
  exact hb.prepend (fun i => 2 * max (sin (x i - c)) 0)
    (fun j => if j.val ≤ k-1-j.val then sin (angle n j) else 0)
    (fun _ => mul_nonneg zero_le_two (le_max_right ..))
    (fun j => by split; exact sine_nonneg hn hk j; exact le_rfl)
    (split_entry x)

theorem arc_bound (b t : ℕ) (hn : 0 < n) (hk : k ≤ n)
    (ht : k ≤ b * 2^t) {x : I → ℝ} (h : ∀ i j, 0 ≤ arc n k x i j) :
    Factors (arc n k x) (b+2*t) := by
  induction t generalizing x k with
  | zero =>
    have hb : k ≤ b := by simpa using ht
    simp only [Nat.mul_zero,add_zero]
    apply Factors.pad (r:=k) _ hb
    exact ⟨arc n k x,fun k j => if k=j then 1 else 0,h,fun k j => by dsimp; split <;> norm_num,
      fun i j => by simp⟩
  | succ t ih =>
    rw [Nat.mul_succ,← add_assoc]
    rw [pow_succ,← mul_assoc] at ht
    exact extend hn hk (ih (by omega) (by omega) (fold_nonneg h))

end RankCompetition.NR01.Restriction
