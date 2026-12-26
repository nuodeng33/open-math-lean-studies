module

public import TR03.WalshBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Any two Walsh columns agree on a controlled fraction of any
nonincreasing nonnegative profile of row masses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03.Walsh
open Finset
variable {s : ℕ} [NeZero s]

/-- Keep the constant row in this estimate. Its mass is subtracted only
after using the estimate on the lightest column of the sorted layout. -/
def Ordered (W : Flat (0 : Fin s)) : Prop :=
  ∀ (f : Fin s → ℝ), Antitone f → (∀ i, 0 ≤ f i) →
    ∀ u v, (∑ i, f i) ≤ 3 * ∑ i, if W.entry i u = W.entry i v then f i else 0

theorem interlace {f : Fin (s*2) → ℝ} (hf : Antitone f) (hp : ∀ i, 0 ≤ f i) :
    ∑ i, f i ≤ f 0 + 2 * ∑ i : Fin s, f (pair i 1) := by
  cases s with
  | zero => exact (NeZero.out (n := 0) rfl).elim
  | succ s =>
    have h : ∑ i : Fin (s+1), f (pair i 0) ≤ f 0 + ∑ i : Fin (s+1), f (pair i 1) := by
      rw [Fin.sum_univ_succ,pair_zero,Fin.sum_univ_castSucc (fun i => f (pair i 1))]
      refine add_le_add le_rfl (le_trans (sum_le_sum fun i _ => ?_)
        (le_add_of_nonneg_right (hp _)))
      apply hf
      change 1 + 2*i.val ≤ 0 + 2*(i.val+1)
      omega
    rw [block_sum,sum_add_distrib]
    linarith only [h]

private theorem same_bit (x y p q : ℝ) (a : Fin 2) :
    (if signed x 0 a = signed y 0 a then p else 0) +
    (if signed x 1 a = signed y 1 a then q else 0) =
      if x = y then p+q else 0 := by
  fin_cases a <;> by_cases h : x=y <;> simp [signed,h]

private theorem opposite_bit {x y p q : ℝ} {a b : Fin 2}
    (h : a ≠ b) (hxy : x*x = y*y) (hp : q ≤ p) (hq : 0 ≤ q) :
    q ≤ (if signed x 0 a = signed y 0 b then p else 0) +
        (if signed x 1 a = signed y 1 b then q else 0) := by
  rcases mul_self_eq_mul_self_iff.mp hxy with hxy | hxy
  · have he : signed x 0 a = signed y 0 b := by simp [signed,hxy]
    rw [ite_eq_left he]
    exact hp.trans (le_add_of_nonneg_right (by split; exact hq; exact le_rfl))
  have he : signed x 1 a = signed y 1 b := by
    fin_cases a <;> fin_cases b <;> simp_all [signed]
  rw [ite_eq_left he]
  exact le_add_of_nonneg_left (by split; exact hq.trans hp; exact le_rfl)

theorem ordered_double {W : Flat (0 : Fin s)} (hw : Ordered W) :
    Ordered (double W) := by
  intro f hf hp u v
  obtain ⟨u,a,rfl⟩ := pair_surj u
  obtain ⟨v,b,rfl⟩ := pair_surj v
  by_cases h : a = b
  · subst b
    let g (i : Fin s) := f (pair i 0) + f (pair i 1)
    have hg : Antitone g := fun _ _ hij => add_le_add (hf (pair_le hij 0)) (hf (pair_le hij 1))
    have hx := hw g hg (fun i => add_nonneg (hp _) (hp _)) u v
    rw [block_sum,block_sum (fun r =>
      if (double W).entry r (pair u a) = (double W).entry r (pair v a) then f r else 0)]
    simp only [double,pair_step,same_bit]
    exact hx
  let g (r : Fin (s*2)) :=
    if (double W).entry r (pair u a) = (double W).entry r (pair v b) then f r else 0
  have hg : 0 ≤ g := fun i => by dsimp only [g]; split; exact hp _; exact le_rfl
  have htop : f 0 ≤ ∑ r, g r := by
    have he : g 0 = f 0 := ite_eq_left (by rw [(double W).top,(double W).top])
    exact he.ge.trans (single_le_sum (f := g) (fun i _ => hg i) (mem_univ _))
  have hodd : ∑ i : Fin s, f (pair i 1) ≤ ∑ r, g r := by
    rw [block_sum g]
    refine sum_le_sum fun i _ => ?_
    simp only [g,double,pair_step]
    refine opposite_bit h (by rw [W.square,W.square]) (hf ?_) (hp _)
    change 0 + 2*i.val ≤ 1 + 2*i.val
    omega
  change ∑ r, f r ≤ 3 * ∑ r, g r
  linarith only [htop,hodd,interlace hf hp]

theorem dyadic (d : ℕ) :
    ∃ W : Flat (0 : Fin (2^d)), Ordered W := by
  induction d with
  | zero =>
    change ∃ W : Flat (0 : Fin 1), Ordered W
    obtain ⟨W⟩ := flat_exists (0 : Fin 1) (d := 0) (by norm_num)
    refine ⟨W,?_⟩
    intro f _ hp u v
    rw [Subsingleton.elim u v]
    simp only [↓reduceIte]
    linarith only [sum_nonneg (s := univ) (fun i _ => hp i)]
  | succ d ih =>
    change ∃ W : Flat (0 : Fin (2^d*2)), Ordered W
    obtain ⟨W,hW⟩ := ih
    exact ⟨double W,ordered_double hW⟩

theorem exists_ordered {d : ℕ} (hs : s = 2^d) : ∃ W : Flat (0 : Fin s), Ordered W := by
  subst s
  exact dyadic d

end TR03.Walsh
