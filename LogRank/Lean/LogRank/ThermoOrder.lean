module

public import LogRank.ThermoCost
public import LogRank.ThermoPair
public import LogRank.BrookFireTerm

/-! The actual inverse chain, with one heat factor per tape entry. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
variable {M : Matrix I (I × I) ℝ} {w ρ κ g σ b : I → ℝ}
    {r ε a : ℝ} {Q : FieldOf I} {H : I → FieldOf I}

def term (M : Matrix I (I × I) ℝ) (w σ : I → ℝ) (r : ℝ) (h : ℕ) :=
  Auriga.scaled (invChain M w h) σ (fun _ => 1)
    (fun x => ∏ j, nozzle r σ (x j))

theorem term_eq (M : Matrix I (I × I) ℝ) (w σ : I → ℝ) (r : ℝ) (h : ℕ)
    (H : I → FieldOf I) :
    contractWord (term M w σ r h) H =
      raiseOne (fun o => (σ o:ℂ) • treat (invChain M w h) (nozzle r σ) H o) := by
  apply congrArg raiseOne
  funext o
  simp only [applyWord,treat,term,Auriga.scaled_apply,Finset.smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [smul_smul,← Complex.ofReal_mul]
  congr 2
  ring

theorem fire_eq (M : Matrix I (I × I) ℝ) (d : ℕ) (w σ : I → ℝ) (r : ℝ)
    (H : I → FieldOf I) :
    fire M d w (nozzle r σ) σ H =
      raiseOne (fun i => (σ i:ℂ) • H i) +
      ∑ n ∈ range d, contractWord (term M w σ r (n+1)) H := by
  have he (o : I) : shift M d w (nozzle r σ) H o =
      H o + ∑ n ∈ range d, treat (invChain M w (n+1)) (nozzle r σ) H o := by
    rw [Brook.shift,sum_range_succ',Fire.treat_zero,add_comm]
  simp only [fire,he,smul_add,mul_add,sum_add_distrib,Finset.smul_sum,
    Finset.mul_sum,term_eq,raiseOne]
  exact congrArg (_ + ·) sum_comm

theorem Run.word (x : Run M w ρ κ g d m r ε) (hs : Valid σ)
    (hh : 1 ≤ h) (hd : h ≤ d) (hq : Within d Q) :
    price d κ (term M w σ r h) Q ≤
      (fee d m r h)^2 * (sqMean d Q + Brook.load d g Q) := by
  have hr := x.radius
  have hz (y : Tape I h) : |∏ j, nozzle r σ (y j)| ≤ (4/r)^h := by
    rw [abs_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun j _ => abs_nonneg (nozzle r σ (y j)))
        (fun j _ => hs.nozzle hr (y j))
  obtain ⟨ha,hb⟩ := x.cert h hh σ (fun _ => 1) (fun y => ∏ j, nozzle r σ (y j))
    2 1 ((4/r)^h) (by norm_num) zero_le_one (by positivity) hs.abs
      (fun _ => by norm_num) hz
  have hu := emit_le (by positivity) ha hb x.rho x.load (fun i => (x.pos i).le)
    x.one hh hd x.layers hq
  exact hu.trans (mul_le_mul_of_nonneg_right (fee_sq m d h r)
    (add_nonneg (sqMean_nn _) (nonneg_load x.rho x.load)))

end LogRank.Thermo
