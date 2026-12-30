import KSFinalHwCount
import Mathlib.Order.Minimal

namespace KSFinal
namespace HodgeWidth

variable {ι : Type*} {S : Set (Vec ι)} [Fintype S]

def feasible (S : Set (Vec ι)) [Fintype S] (x : Vec ι) (p : ℕ × (S → ℕ)) : Prop :=
  0 < p.1 ∧ resultant p.2 = p.1 • x

def atoms (S : Set (Vec ι)) [Fintype S] (x : Vec ι) :=
  {p | Minimal (feasible S x) p}

theorem finite_atoms (x : Vec ι) : (atoms S x).Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)

theorem peel_atom {x : Vec ι} {k n : ℕ}
    (hk : 0 < k) (h : Word S n (k • x)) :
    ∃ p ∈ atoms S x, p.1 ≤ k ∧ count p.2 ≤ n ∧
      Word S (n - count p.2) ((k-p.1) • x) := by
  obtain ⟨m,rfl,eq⟩ := h.counts
  obtain ⟨p,l,hp⟩ := exists_minimal_le_of_wellFoundedLT (feasible S x) (k,m) ⟨hk,eq⟩
  have a : p.1 ≤ k := l.1
  have b : p.2 ≤ m := l.2
  have sub := subtract_counts b
  rw [eq,hp.1.2] at sub
  have e : (k-p.1) • x = k • x - p.1 • x := by
    rw [eq_sub_iff_add_eq,←add_smul,Nat.sub_add_cancel a]
  exact ⟨p,hp,a,Finset.sum_le_sum fun i _ => b i, by rwa [e]⟩

theorem slope_on_words {x : Vec ι} (a b : ℕ)
    (h : ∀ p ∈ atoms S x, p.1 * a ≤ count p.2 * b)
    (k n : ℕ) (w : Word S n (k • x)) : k*a ≤ n*b := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hk : k = 0
    · simp [hk]
    obtain ⟨p,hp,f,r,t⟩ := peel_atom (Nat.pos_of_ne_zero hk) w
    have e : 0 < p.1 := hp.1.1
    have z := ih _ (show k-p.1 < k by omega) _ t
    have d := Nat.add_le_add z (h p hp)
    rwa [←Nat.add_mul, ←Nat.add_mul, Nat.sub_add_cancel f, Nat.sub_add_cancel r] at d

/-- The best rational slope is attained at a finite atom and all its repetitions. -/
theorem ray_minimum {x : Vec ι} (r : Reach S x) :
    ∃ a b : ℕ, 0 < b ∧ Word S a (b • x) ∧
      ∀ k n : ℕ, Word S n (k • x) → k*a ≤ n*b := by
  obtain ⟨l,w⟩ := r
  obtain ⟨m,hm,_⟩ := peel_atom (x := x) (k := 1) (n := l)
    (by decide) (by simpa using w)
  let ratio : ℕ × (S → ℕ) → ℚ := fun p => (count p.2 : ℚ) / p.1
  obtain ⟨p,hp,best⟩ := Set.exists_min_image (atoms S x) ratio (finite_atoms x) ⟨m,hm⟩
  have pos : 0 < p.1 := hp.1.1
  refine ⟨count p.2,p.1,pos,?_,slope_on_words _ _ ?_⟩
  · rw [← hp.1.2]; exact words_from_counts _
  intro q hq
  have other : 0 < q.1 := hq.1.1
  have e := (div_le_div_iff₀ (by exact_mod_cast pos : 0 < (p.1:ℚ))
    (by exact_mod_cast other : 0 < (q.1:ℚ))).mp (best _ hq)
  rw [mul_comm q.1]
  exact_mod_cast e

end HodgeWidth
end KSFinal
