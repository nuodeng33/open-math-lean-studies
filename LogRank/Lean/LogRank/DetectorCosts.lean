module

public import LogRank.DetectorPowers
public import LogRank.CrossPreparation
public import LogRank.MatchEqual

/-! Testing a crossed pair at a dyadic scale. The only input to
the independent-label bound is the tail of the witness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


omit [Fintype Y]
variable {V : Finset Y} {Q : Matrix Z (H × L) ℝ} {p : ℕ}

omit [Fintype H] [Fintype L] in
theorem pure_eq (v : H → ℝ) (w : L → ℝ) (g : ℕ) :
    Match.pure v w g = pair (mono v g) (mono w g) := by
  funext x
  exact Finset.prod_mul_distrib

theorem ordered_en (v w : I → ℝ) : en (v-w) = en (w-v) := by
  rw [en_sub,en_sub,dotProduct_comm v w,add_comm (en v)]

variable (C : Moment.CrossWitness Q (b^64) b⁻¹ V)

theorem crossing_fit (hQ : Moment.Contractive Q) (hb : 8 ≤ b) (hn : b^2 ≤ p) (i : V) :
    ∃ k, en (pair (mono (C.v i) (256*p)) (mono (C.w i) (256*p)) -
       (Match.amplifier Q p)ᵀ *ᵥ k) + (1/b^(8*p)) * en k ≤ 2/2^p := by
  have hb0 : 0 < b := by linarith
  have hh : C.c i ⬝ᵥ C.c i ≤ b^2 := by simpa using C.budget i
  obtain ⟨k,hk,he⟩ := Match.amplifier_complete (Q := Q) (B := C.B i) hQ
    (C.left i) (C.right i) (C.short_trans i) (C.apply_left i) (C.apply_right i)
    (fun a c => congrFun (C.lift i) (a,c)) (by nlinarith) hh p
  refine ⟨k,?_⟩
  rw [ordered_en,← pure_eq]
  apply le_trans (add_le_add (he.trans (match_error hn))
    ((mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1/b^(8*p))).trans (match_budget hb _)))
  rw [← add_div,one_add_one_eq_two]

theorem unit_response (hQ : Moment.Contractive Q) (i j : V) :
    Moment.test Q (Moment.tens (C.v i) (C.w j)) ≤ 1 := by
  apply (hQ _).trans
  change en (pair (C.v i) (C.w j)) ≤ 1
  rw [en_pair]
  exact le_of_eq (by rw [en,en,C.left,C.right,one_mul])

theorem power_flag (hb : 8 ≤ b) (ha : 0 ≤ a) (hu : a ≤ 1) (p : ℕ) :
    a^p ≤ 1/b^(48*p) + (if 2*(b^8+2)/(b^64 * (b⁻¹)^2) < a then (1:ℝ) else 0) := by
  have hp : 0 < b := by linarith
  split
  · exact (pow_le_one₀ ha hu).trans (le_add_of_nonneg_left (by positivity))
  rename_i h
  rw [add_zero,pow_mul,← _root_.one_div_pow]
  exact pow_le_pow_left₀ ha ((le_of_not_gt h).trans (crossing_threshold hb)) p

theorem signal_power (hQ : Moment.Contractive Q) (hb : 8 ≤ b) (hh : (p:ℝ) ≤ b^4) :
    (∑ i : V, ∑ j : V, (Moment.test Q (Moment.tens (C.v i) (C.w j)))^p) ≤
      (Fintype.card V:ℝ)^2 * (2*(1/b^(48*p))) := by
  apply le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    power_flag hb (Angle.nn _) (unit_response C hQ i j) p)))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
  have hh' := (C.tail (b^8)).trans
    (mul_le_mul_of_nonneg_right (rare_crossing hb hh) (sq_nonneg _))
  exact (add_le_add le_rfl hh').trans_eq (by ring)

theorem crossing_loss (hQ : Moment.Contractive Q) (hb : 8 ≤ b) (hp : 0 < p)
    (hh : (p:ℝ) ≤ b^4) :
    (∑ i : V, ∑ j : V, en (Match.amplifier Q p *ᵥ
      pair (mono (C.v i) (256*p)) (mono (C.w j) (256*p)))) ≤
       (Fintype.card V:ℝ)^2 * (1/b^(8*p)) * (1/b^(22*p)) := by
  let R (i j : V) := Moment.test Q (Moment.tens (C.v i) (C.w j))
  have hr (i j : V) : en (Match.amplifier Q p *ᵥ
      pair (mono (C.v i) (256*p)) (mono (C.w j) (256*p))) ≤ 2^(2*p)*(R i j)^p := by
    rw [← pure_eq]
    exact Match.amplifier_sound hQ (C.left i) (C.right j) p
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hr i j)
  simp only [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (signal_power C hQ hb hh) (by positivity))
  rw [mul_left_comm, mul_assoc ((Fintype.card V:ℝ)^2) (1/b^(8*p))]
  exact mul_le_mul_of_nonneg_left (cross_factor hb hp) (sq_nonneg _)

end LogRank.Compression
