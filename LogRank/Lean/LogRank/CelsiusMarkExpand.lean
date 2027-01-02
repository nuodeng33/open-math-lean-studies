module

public import LogRank.CelsiusMark
public import LogRank.CelsiusMean

/-! Double insertion and the matching expansion after diagonal scaling. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

def marked (g : I → ℝ) (p : Index I d) := fee p * charge g p.2
def heated (a : I → ℝ) (p : Index I d) := fee p * (gain a p.2)^2

theorem two_marks (g : I → ℝ) (S : FieldOf I → FieldOf I → ℝ) (hf : Within k F)
    (hg : Within m G) (n : ℕ) :
    (∑ i, ∑ j, g i * g j *
      (∑ p : Index I n, fee p * ∑ q : Index I n, fee q *
        S (sample p (part i F)) (sample q (part j G)))) =
    ∑ p : Index I (n+1), marked g p * ∑ q : Index I (n+1), marked g q *
      S (sample p F) (sample q G) := by
  let T (X : FieldOf I) :=
    ∑ q : Index I (n+1), marked g q * S X (sample q G)
  refine Eq.trans ?_ (mark_insert g T hf n)
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc (g i),← mul_sum (a := g i)]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  refine Eq.trans ?_ (congrArg (fee p * ·) (mark_insert g (S (sample p (part i F))) hg n))
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem marked_expand (g : I → ℝ) (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    (∑ i, ∑ j, g i * g j * sqMean d (part i F * part j G)) =
      ∑ p : Index I (d+1), marked g p * ∑ q : Index I (d+1), marked g q *
        (bracket d (sample p F) (sample q G))^2 := by
  refine Eq.trans ?_ (two_marks g (fun X Y => (bracket d X Y)^2) hf hg d)
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (g i * g j * ·)
    (product_expand (hf.part i) (hg.part j) (by omega) le_rfl)

theorem heated_expand (a : I → ℝ) (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d)
    (hn : d ≤ n) :
    sqMean d (tintField a F * tintField a G) =
      ∑ p : Index I n, heated a p * ∑ q : Index I n, heated a q *
        (bracket d (tintField a (sample p F)) (tintField a (sample q G)))^2 := by
  rw [product_expand (within_tint a hf) (within_tint a hg) hk hn]
  simp only [mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
    rw [sample_tint a p hf,sample_tint a q hg,bracket_smul_left,bracket_smul_right,
      heated,heated]
    ring

end LogRank.Celsius
