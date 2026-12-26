module

public import RankCompetition.NR01.ShadowSecant

/-!
# Parallel sides and the axis of two intersecting sides
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}


variable [NeZero n] {a b i j : Fin n}

def incidentAt (a i : Fin n) : Prop := i = a ∨ i = a+1

theorem zero_at (hn : 3 ≤ n) : slack n a i = 0 ↔ incidentAt a i := by
  rw [zero_iff hn,Pair.incident_iff,succ_eq]
  rfl

omit [NeZero n] in
theorem opp_sum (ho : root a + root b = 0) (i : Fin n) :
    half n * ((slack n a i + slack n b i : ℝ) : ℂ) = 1 + spin n := by
  have h := precise a i
  have h' := precise b i
  have eq : root b = -root a := by linear_combination ho
  rw [eq] at h'
  rw [Complex.ofReal_add]
  apply mul_left_cancel₀ (mul_ne_zero (nz a) (nz i))
  linear_combination (1/2:ℂ) * h' - (1/2:ℂ) * h

omit [NeZero n] in
theorem sum_equal (ho : root a + root b = 0) {c d : Fin n}
    (ho' : root c + root d = 0) (i : Fin n) :
    slack n a i + slack n b i = slack n c i + slack n d i := by
  apply Complex.ofReal_injective
  exact mul_left_cancel₀ (show half n ≠ 0 from Complex.exp_ne_zero _)
    ((opp_sum ho i).trans (opp_sum ho' i).symm)

omit [NeZero n] in
theorem sides_only (hn : 3 ≤ n)
    (hab : a ≠ b) (h : chordDet (root a) (spin n * root a)
      (root b) (spin n * root b) (root i) (spin n * root i) = 0) :
    i = a ∨ i = b := by
  have he := equation ((root_inj n).ne hab.symm) h
  have hz : spin n ≠ 0 := Complex.exp_ne_zero _
  have hc : (root i - root a) * (root i - root b) = 0 := by
    apply (mul_eq_zero.mp (show (spin n * (1+spin n)) *
        ((root i - root a) * (root i - root b)) = 0 by linear_combination he)).resolve_left
    exact mul_ne_zero hz (twist_ne hn)
  exact (mul_eq_zero.mp hc).imp (fun e => root_inj _ (sub_eq_zero.mp e))
    (fun e => root_inj _ (sub_eq_zero.mp e))

theorem axial (hn : 3 ≤ n) (hc : Nat.Coprime 3 n)
    (hab : a ≠ b) (hf : a ≠ b+1) (hg : b ≠ a+1)
    (ho : root a + root b ≠ 0) (hia : ¬incidentAt a i) (hib : ¬incidentAt b i)
    (h : chordDet (root a) (spin n * root a) (root b) (spin n * root b)
      (root i) (root j) = 0) :
    root i + root j = 0 ∧ (root i)^2 = spin n * root a * root b := by
  have hij : root i ≠ spin n * root j := by
    intro e
    have he : chordDet (root a) (spin n * root a)
        (root b) (spin n * root b) (root j) (spin n * root j) = 0 := by
      rw [← e]
      unfold chordDet at *
      linear_combination h
    have hj : i = j+1 := root_inj _ (e.trans (step j).symm)
    rcases sides_only hn hab he with rfl|rfl
    · exact hia (Or.inr hj)
    exact hib (Or.inr hj)
  have hji : root j ≠ spin n * root i := by
    intro e
    rw [e] at h
    exact (sides_only hn hab h).elim (fun e' => hia (Or.inl e')) (fun e' => hib (Or.inl e'))
  have hζ : (spin n)^n = 1 := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one
  have he := ((third_chord (by omega) hc (is_root a) (is_root b) (is_root i) (is_root j)
    hζ ((root_inj n).ne hab.symm) (by rw [← step]; exact (root_inj n).ne hf)
    (by rw [← step]; exact (root_inj n).ne hg) hij hji h).resolve_left ho)
  have he' := equation ((root_inj n).ne hab.symm) h
  rw [he,mul_zero] at he'
  have h0 := (mul_eq_zero.mp he').resolve_left (twist_ne hn)
  exact ⟨he,by linear_combination root i * he - h0⟩

end RankCompetition.NR01.Odd.Cubic
