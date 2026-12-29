module

public import LogRank.JointPickCompare

/-! The same optimizer gives an absolute cost bound and a relative lower bound on the minority density in all large subrectangles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {t L s ε θ : ℝ}

variable {f : X → Y → Bool} {w : Bool} {S U : Finset X} {T V : Finset Y} {p : ℝ}
open Moment

variable [Fintype I] [Fintype J] {z : Matrix X I ℝ} {v : Matrix Y J ℝ}

open StatePick (merit view avg_bounded avg_rank log_scale from_log)

theorem keep (hz : Bounded z k) (hv : Bounded v k) (ht : 0 ≤ t) (hl : 0 ≤ L)
    (hs : 0 < s) (ha : s ≤ 1) (hb : 1 ≤ (2:ℝ)^b*s)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hU : U.Nonempty) (hV : V.Nonempty)
    (hsu : S ⊆ U) (htv : T ⊆ V)
    (hc : score f z v t L s w U V ≤ score f z v t L s w S T)
    (hd : 2*t*(1+k)+L*(b+1:ℝ) ≤ d) :
    U.card ≤ 2^(2*d)*S.card ∧ V.card ≤ 2^(2*d)*T.card := by
  have hp := add_pos_of_nonneg_of_pos (rate_nn f w S T) hs
  have hq := add_pos_of_nonneg_of_pos (rate_nn f w U V) hs
  have he : log (rate f w U V+s) - log (rate f w S T+s) ≤ (b:ℝ)+1 := by
    rw [← log_div hq.ne' hp.ne']
    have h : (rate f w U V+s)/(rate f w S T+s) ≤ (2:ℝ)^(b+1) := by
      rw [div_le_iff₀ hp,pow_succ',mul_assoc]
      linarith only [ha,hb,rate_le f w hU hV,mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (rate_nn f w S T) : s ≤ rate f w S T+s) (by positivity :
          (0:ℝ) ≤ 2^b)]
    apply (log_le_log (div_pos hq hp) h).trans
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
    exact mul_le_of_le_one_right (by positivity)
      ((log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num))
  have hh := (compare hz hv ht hS hT hU hV hc).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left he hl) _).trans hd)
  have nn {A : Type} {P Q : Finset A} (h : P ⊆ Q) (hn : P.Nonempty) :
      0 ≤ log ((Q.card:ℝ)/P.card) :=
    log_nonneg ((one_le_div (card_real hn)).mpr (Nat.cast_le.mpr (card_le_card h)))
  exact ⟨from_log hU.card_pos hS.card_pos ((le_add_of_nonneg_right (nn htv hT)).trans hh),
    from_log hV.card_pos hT.card_pos ((le_add_of_nonneg_left (nn hsu hS)).trans hh)⟩

def Floor (f : X → Y → Bool) (w : Bool) (S : Finset X) (T : Finset Y)
    (n : ℕ) (ε : ℝ) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ T, S.card ≤ 2^n*U.card → T.card ≤ 2^n*V.card →
    (1-ε)*rate f w S T ≤ rate f w U V

theorem Best.floor (h : Best f z v t L s w S T)
    (hz : Bounded z k) (hv : Bounded v k) (ht : 0 ≤ t) (hl : 0 < L)
    (hs : 0 < s) (ha : s ≤ rate f w S T)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hd : 2*(2*t*(1+k)+2*n) ≤ L*ε) : Floor f w S T n ε := by
  intro U hu V he h₁ h₂
  have hU := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hS.card_pos.trans_le h₁))
  have hV := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hT.card_pos.trans_le h₂))
  have hq := compare hz hv ht hS hT hU hV (h w U hu V he hU hV)
  have hx := log_scale hS.card_pos hU.card_pos h₁
  have hy := log_scale hT.card_pos hV.card_pos h₂
  rw [log_div (card_real hS).ne' (card_real hU).ne'] at hx
  rw [log_div (card_real hT).ne' (card_real hV).ne'] at hy
  rw [log_div (card_real hU).ne' (card_real hS).ne',
    log_div (card_real hV).ne' (card_real hT).ne'] at hq
  have hp := add_pos_of_nonneg_of_pos (rate_nn f w S T) hs
  have hu' := add_pos_of_nonneg_of_pos (rate_nn f w U V) hs
  have ht' := (le_div_iff₀ hp).mp (slope hu' hp)
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_right hq hp.le, mul_le_mul_of_nonneg_left ht' hl.le,
    mul_le_mul_of_nonneg_right hx hp.le, mul_le_mul_of_nonneg_right hy hp.le,
    mul_le_mul_of_nonneg_right hd (rate_nn f w S T),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*t*(1+k)+2*(n:ℝ) by positivity)]

end LogRank.JointPick
