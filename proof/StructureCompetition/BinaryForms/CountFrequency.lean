module

public import StructureCompetition.BinaryForms.Frequency

/-! Determine the frequency by separation within a half-turn and by an explicit family of critical points. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {s u : ℝ} {w : ℝ → ℝ} {S : Finset ℝ}

theorem separation_sum (hn : S.Nonempty)
    (hs : ∀ x∈S, ∀ y∈S, x<y → π≤u*(y-x)) :
    ((S.card:ℝ)-1)*π≤u*(S.max' hn-S.min' hn) := by
  induction S using Finset.induction_on_max with
  | empty => exact (Finset.not_nonempty_empty hn).elim
  | insert t S hl ih =>
    by_cases h : S.Nonempty
    · have hm := S.max'_mem h
      have hh := ih h (fun x hx y hy => hs x (Finset.mem_insert_of_mem hx)
        y (Finset.mem_insert_of_mem hy))
      have he := hs _ (Finset.mem_insert_of_mem hm) t (Finset.mem_insert_self _ _) (hl _ hm)
      rw [Finset.max'_insert _ _ h,Finset.min'_insert _ _ h,
        max_eq_left (hl _ hm).le,min_eq_right (hl _ (S.min'_mem h)).le,
        Finset.card_insert_of_notMem (fun ht => (hl t ht).false),Nat.cast_add,Nat.cast_one]
      linarith only [hh,he]
    have e := Finset.not_nonempty_iff_eq_empty.mp h
    subst S
    simp

theorem frequency_lower (h : Support d P S w) (hs : Active d P s) (hu : 0<u)
    (hf : ∀ x, traceForm d P x=traceForm d P s*cos (u*(x-s))) :
    (S.card:ℝ)≤u := by
  have hn := h.nonempty
  have ht {x y : ℝ} := angle_separation hf hu hs (x := x) (y := y)
  have he := separation_sum hn (u := u) (fun x hx y hy => ht (h.sign x hx) (h.sign y hy))
  have hl := h.lift.loc _ (S.min'_mem hn)
  have hr := h.lift.loc _ (S.max'_mem hn)
  have hv : |traceForm d P (S.min' hn+π)|=1 := by
    rw [antipodal,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact h.sign _ (S.min'_mem hn)
  have hi := ht (h.sign _ (S.max'_mem hn)) hv (by linarith only [hl.1,hr.2])
  apply (mul_le_mul_iff_left₀ pi_pos).mp
  linarith only [he,hi]

theorem frequency_upper (hp : Form d P) (hb : Feasible d P) (hn : Nonconstant d P)
    (hs : Active d P s) (hu : 0<u) (hf : ∀ x, traceForm d P x=traceForm d P s*cos (u*(x-s))) :
    u≤d := by
  by_contra! he
  let t (j : ℕ) := s-(j:ℝ)*π/u
  have hi : StrictAnti t := by
    intro i j hij
    exact sub_lt_sub_left (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i:ℝ)<j) pi_pos) hu) _
  let T := (Finset.range (d+1)).image t
  have hc : T.card=d+1 := by rw [show T=_ from rfl,
    Finset.card_image_of_injective _ hi.injective,Finset.card_range]
  have hx (x) (hx : x∈T) : x∈Ioc (s-π) (s-π+π) ∧ Active d P x := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hl : (j:ℝ)<u := (show (j:ℝ)≤d by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt he
    constructor
    · have hv := (div_lt_iff₀ hu).mpr ((mul_lt_mul_of_pos_right hl pi_pos).trans_eq
        (mul_comm _ _))
      unfold t
      exact ⟨by linarith only [hv],by linarith only [show 0≤(j:ℝ)*π/u by positivity]⟩
    rw [Active,hf,abs_mul,show |traceForm d P s|=1 from hs,one_mul,
      show u*(t j-s)= -((j:ℝ)*π) by unfold t;field_simp;ring,cos_neg,
      cos_nat_mul_pi,abs_pow,abs_neg,abs_one,one_pow]
  have hm := RootMass.of_orders (S := T) (w := fun _ => 1) (f := traceForm d (rotor d P))
    (fun x ht => (hx x ht).1)
    (fun x ht => ⟨contact_stationary hp hb (hx x ht).2,trivial⟩) le_rfl
  have hv := hm.degree hp.rotor (rotor_ne_zero hp hn)
  simp [hc] at hv

end
end StructureCompetition.BinaryForms
