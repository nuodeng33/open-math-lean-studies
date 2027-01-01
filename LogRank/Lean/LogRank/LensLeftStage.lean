module

public import LogRank.LensLeftSketch

/-! The split independent bound and rank descent use the unchanged smaller base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lens.Left

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale Frost
variable {d p t a e r : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
variable {P : Matrix (Words H L d a) (Words H L d a) ℝ}
variable {b : ℕ}

theorem independent (C : Lens.Left.Witness Q d t V) (hQ : Contractive Q)
    (h : Room d e b) (ht : t = b^(8*d)) (hp : Smooth Q d t a P)
    (ha₀ : 0 < a) (ha : (a:ℝ) ≤ (t:ℝ)^(2*d+1)) :
    (∑ i : V, ∑ j : V, en (P *ᵥ
      pair (mono (C.v i) (length d*(d*a))) (mono (C.w j) (length d*(d*a))))) ≤
       (Fintype.card V:ℝ)^2 * slack (d*a) * (1/(b:ℝ)^(22*(d*a))) := by
  have hd : 0 < d := by have := h.order; omega
  have h₀ := h.pos
  let K := 1/(b:ℝ)^(27*(d*a))
  have hh (i j : V) : en (P *ᵥ
        pair (mono (C.v i) (length d*(d*a))) (mono (C.w j) (length d*(d*a)))) ≤
      K + (if ¬ Split Q d t (C.v i) (C.w j) then (1:ℝ) else 0) := by
    split
    · unfold Smooth at hp
      refine (hp.short _).trans ?_
      change en (pair _ _) ≤ _
      rw [en_pair,en_mono,en_mono,show en (C.v i) = 1 from C.left i,
          show en (C.w j) = 1 from C.right j,one_pow,one_mul]
      exact le_add_of_nonneg_left (by unfold K; positivity)
    rename_i hs
    rw [add_zero,← pure_eq]
    exact split_bound hQ hp h ht ha₀ (C.right j) (not_not.mp hs)
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hh i j)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
  have he := C.tail.trans (mul_le_mul_of_nonneg_right (rare_charge h ht ha) (sq_nonneg _))
  apply le_trans (add_le_add le_rfl he)
  apply le_trans _ (show (V.card:ℝ)^2 * (K+K) ≤ _ from by
    rw [mul_assoc ((V.card:ℝ)^2) (slack (d*a))]
    exact mul_le_mul_of_nonneg_left (average_charge h (by positivity : 0 < d*a)) (sq_nonneg _))
  unfold K
  exact le_of_eq (by ring)

theorem detector_stage (C : Lens.Left.Witness Q d t V) (hQ : Contractive Q)
    (h : Room d e b) (ht : t = b^(8*d))
    (hl : (t^d)^2 ≤ a) (ha : (a:ℝ) ≤ (t:ℝ)^(2*d+1)) :
    MatchScale.Test C.v C.w d b (d*a) := by
  have hR := raise_base h ((power_ge h).trans_eq ht.symm)
  have ht₀ := hR.pos
  obtain ⟨P,hP⟩ := smooth_exists ht₀ Q d a
  have h₁ (i) : en (mono (C.v i) (length d*(d*a))) = 1 := by
    rw [en_mono,show en (C.v i) = 1 from C.left i,one_pow]
  have h₂ (i) : en (mono (C.w i) (length d*(d*a))) = 1 := by
    rw [en_mono,show en (C.w i) = 1 from C.right i,one_pow]
  exact cross_recovery h₁ h₂ (by unfold slack; positivity)
    (Lens.Left.paired_fit C hQ hR hl hP) (Lens.Left.independent C hQ h ht hP (lt_of_lt_of_le (by positivity) hl) ha)

theorem impossible (hs : Scale d e t) (hr : r ≤ t^e)
    (hV : V.Nonempty) (hQ : Contractive Q) (hm : Angle.mass Q ≤ r)
    (C : Lens.Left.Witness Q d t V) (hvr : listRank C.v ≤ r) : False := by
  have : Nonempty V := hV.coe_sort
  obtain ⟨b,ht,h⟩ := hs
  have hb := (power_ge h).trans_eq ht.symm
  have hR := raise_base h hb
  have hn := hR.pos
  have hp : (0:ℝ) < r := (C.mass_pos (Classical.choice hV.coe_sort)).trans_le hm
  have hk : 0 < MatchScale.height d (e*(8*d)+2*d*(8*d)) := Nat.mul_pos (long d) (by omega)
  let p := d*(t^d)^2
  have hi := C.sketch (by positivity) hm hvr (length d*p)
  have hsize : p ≤ length d*p := Nat.le_mul_of_pos_left _ (long d)
  have hi' := hi.enlarge
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^p)
      (pow_le_pow_right₀ (by norm_num) hsize))
  obtain ⟨j,hj,hbad⟩ := missing (v := C.v) (w := C.w) C.left C.right h hk
    ((slots h).trans (Nat.mul_le_mul_left d
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb d) 2)))
    (by unfold rankPrice; positivity) hi' (sketch_price h ht hr)
  apply hbad
  rw [replication,Nat.mul_assoc]
  exact Lens.Left.detector_stage C hQ h ht (Nat.le_mul_of_pos_right _ (by positivity))
    (upper hR hj)

end LogRank.Lens.Left
