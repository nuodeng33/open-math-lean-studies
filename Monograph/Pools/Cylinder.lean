module

public import Pools.Moment

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J A : Type} [DecidableEq J] [DecidableEq A] {R : Finset J} {j : J}
  {f g : J → A} {a : A} {b w : ℝ}

def Matches (R : Finset J) (f g : J → A) := ∀ j ∈ R, f j = g j

open Classical in
def cylinder (R : Finset J) (f g : J → A) (w : ℝ) := if Matches R f g then w else 0

omit [DecidableEq A] in
lemma update_matches : Matches R (Function.update f j a) g ↔
    Matches (R.erase j) f g ∧ (j ∈ R → a = g j) := by
  constructor
  · intro hit
    refine ⟨?_,fun hj => by simpa using hit j hj⟩
    intro k hk
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hk
    simpa only [Function.update_of_ne ne] using hit k mem
  rintro ⟨old,spec⟩ k hk
  by_cases eq : k = j
  · subst k;rw [Function.update_self];exact spec hk
  rw [Function.update_of_ne eq]
  exact old k (Finset.mem_erase.mpr ⟨eq,hk⟩)

omit [DecidableEq J] [DecidableEq A] in
lemma cylinder_pos (R : Finset J) (f g : J → A) (pos : 0 ≤ w) : 0 ≤ cylinder R f g w := by
  unfold cylinder
  split <;> simp [pos]

lemma cylinder_hit (hj : j ∈ R) (f g : J → A) (a : A) (w : ℝ) :
    cylinder R (Function.update f j a) g w =
      (if a=g j then 1 else 0)*cylinder (R.erase j) f g w := by
  unfold cylinder
  by_cases old : Matches (R.erase j) f g
  · by_cases eq : a=g j
    · rw [ite_eq_left (update_matches.mpr ⟨old,fun _ => eq⟩),ite_eq_left eq,ite_eq_left old,one_mul]
    rw [ite_eq_right (fun h => eq ((update_matches.mp h).2 hj)),ite_eq_right eq,zero_mul]
  rw [ite_eq_right (fun h => old (update_matches.mp h).1),ite_eq_right old,mul_zero]

omit [DecidableEq A] in
lemma cylinder_skip (hj : j ∉ R) (f g : J → A) (a : A) (w : ℝ) :
    cylinder R (Function.update f j a) g w = cylinder (R.erase j) f g w := by
  unfold cylinder
  by_cases old : Matches (R.erase j) f g
  · rw [ite_eq_left (update_matches.mpr ⟨old,fun h => (hj h).elim⟩),ite_eq_left old]
  rw [ite_eq_right (fun h => old (update_matches.mp h).1),ite_eq_right old]

variable [Fintype A] [Nonempty A]

def Sufficient (A : Type) [Fintype A] (W : Finset A) (b : ℝ) :=
  (Fintype.card A:ℝ) ≤ b*W.card

omit [DecidableEq A] in
lemma Sufficient.nonempty {W : Finset A} (h : Sufficient A W b) : W.Nonempty := by
  by_contra no
  unfold Sufficient at h
  rw [Finset.not_nonempty_iff_eq_empty.mp no,card_empty,Nat.cast_zero,mul_zero] at h
  exact (show 0 < (Fintype.card A:ℝ) by positivity).not_ge h

lemma Sufficient.single {W : Finset A} (h : Sufficient A W b) (a : A) :
    (𝔼 x : W, if x.val=a then (1:ℝ) else 0) ≤ b/(Fintype.card A:ℝ) := by
  have low : 0 < (W.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h.nonempty
  have le : (univ.filter (fun x : W => x.val=a)).card ≤ 1 :=
    card_le_one.mpr fun _ hx _ hy => Subtype.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,Fintype.card_coe]
  refine le_trans (div_le_div_of_nonneg_right (by exact_mod_cast le : _ ≤ (1:ℝ)) low.le) ?_
  rw [div_le_div_iff₀ low (by positivity),one_mul]
  exact h

end
end MultiplicationBudget.Pools
