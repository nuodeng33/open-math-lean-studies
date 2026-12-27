module

public import RankCompetition.NR01.GaleTenResidue

/-!
# A pair of separated arcs and two terminal tests at order 40
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Forty

variable {a b c d i j k l p q r s : Fin 40}

def double (a b : ℕ) : Bool :=
  (List.range a).any fun k => decide (2 ≤ k ∧ k+1 < a) && test 0 1 a (a-1) (a+b) k

theorem no_two_gaps {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : a+b+2 ≤ 40)
    (h : double a b) (g : double b (40-a-b)) : False := by
  have ht : (List.range 35).all (fun a => (List.range 35).all fun b =>
      !decide (4 ≤ a ∧ 4 ≤ b ∧ a+b+2 ≤ 40) || !double a b || !double b (40-a-b)) := by
    decide +kernel
  have h' := List.all_eq_true.mp (List.all_eq_true.mp ht _ (List.mem_range.mpr
    (by omega : a < 35))) _ (List.mem_range.mpr (by omega : b < 35))
  simp [ha,hb,hc,h,g] at h'

theorem terminal {r s : ℕ} (hr : r < 39) (hs : 3 ≤ s) (hl : s < r)
    (h : test 0 39 1 r 2 s) :
    (r = 38 ∧ s = 37) ∨ (r = 36 ∧ s = 18) ∨ (r = 21 ∧ s = 3) := by
  have ht : (List.range 39).all (fun u => (List.range u).all fun v =>
      !decide (3 ≤ v) || !test 0 39 1 u 2 v ||
        decide ((u = 38 ∧ v = 37) ∨ (u = 36 ∧ v = 18) ∨ (u = 21 ∧ v = 3))) := by
    decide +kernel
  have h' := List.all_eq_true.mp (List.all_eq_true.mp ht r (List.mem_range.mpr hr)) s
    (List.mem_range.mpr hl)
  simpa [hs,h] using h'

theorem across_two {d u : ℕ} (hd : d ≤ 22) (hu : 4 ≤ u) (hv : u+1 < d)
    (h : test 0 u 2 3 d (d-1)) : False := by
  have ht : (List.range 23).all (fun a => (List.range a).all fun b =>
      !decide (4 ≤ b ∧ b+1 < a) || !test 0 b 2 3 a (a-1)) := by
    decide +kernel
  have h' := List.all_eq_true.mp (List.all_eq_true.mp ht d (List.mem_range.mpr
    (by omega : d < 23))) u (List.mem_range.mpr (by omega))
  simp [hu,hv,h] at h'

theorem four_reverse {q r s t : ℕ} (hq : q < 40) (hr : r < q) (hs : s < r)
    (ht : t < s) (hl : 4 ≤ t) (h : test 0 q 1 r 2 s) (g : test 0 q 1 r 3 t) :
    q = t+3 := by
  have hc : (List.range 40).all (fun a => (List.range a).all fun b =>
      (List.range b).all fun c => !test 0 a 1 b 2 c ||
        (List.range c).all fun d => !decide (4 ≤ d) || !test 0 a 1 b 3 d || decide (a = d+3)) := by
    decide +kernel
  have he := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc q
    (List.mem_range.mpr hq)) r (List.mem_range.mpr hr)) s (List.mem_range.mpr hs)
  simp only [h,Bool.not_true,Bool.false_or] at he
  simpa [hl,g] using List.all_eq_true.mp he t (List.mem_range.mpr ht)

end Forty

end RankCompetition.NR01.Odd.Ten
