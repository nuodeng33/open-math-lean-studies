module

public import LogRank.ScoreBoost

/-! Turning signed real factorizations into positive rectangle
scores with the loss charged to total pointwise variation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y I : Type} [Fintype I] {L : ℝ}

def orient (b : Bool) (z : ℝ) : ℝ := if b then z else -z

theorem piece_cost (a : X → ℝ) (b : Y → ℝ) (h : ∀ x y, |a x*b y| ≤ L) (hp : 0 ≤ L) :
    Cost (fun x y => |a x*b y| + a x*b y) (4*L) := by
  let U := fun x y => (2*max (a x) 0)*max (b y) 0
  let V := fun x y => (2*max (-a x) 0)*max (-b y) 0
  have hu : Cost U (2*L) := by
    apply Cost.separable (fun x => 2*max (a x) 0) (fun y => max (b y) 0)
      (fun _ => by positivity) (fun _ => by positivity) _ (by positivity)
    intro x y
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_mul (max_le (le_abs_self _) (abs_nonneg _))
      (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) (abs_nonneg _)).trans
        (by rw [← abs_mul]; exact h _ _)
  have hv : Cost V (2*L) := by
    apply Cost.separable (fun x => 2*max (-a x) 0) (fun y => max (-b y) 0)
      (fun _ => by positivity) (fun _ => by positivity) _ (by positivity)
    intro x y
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_mul (max_le (neg_le_abs _) (abs_nonneg _))
      (max_le (neg_le_abs _) (abs_nonneg _)) (le_max_right _ _) (abs_nonneg _)).trans
        (by rw [← abs_mul]; exact h _ _)
  have he : (fun x y => |a x*b y|+a x*b y) = U+V := by
    funext x y
    simp only [Pi.add_apply,U,V,abs_mul]
    rcases le_total 0 (a x) with h₁|h₁ <;> rcases le_total 0 (b y) with h₂|h₂
    · rw [abs_of_nonneg h₁,max_eq_left h₁,max_eq_right (neg_nonpos.mpr h₁),
        abs_of_nonneg h₂,max_eq_left h₂,max_eq_right (neg_nonpos.mpr h₂)]
      ring
    · rw [abs_of_nonneg h₁,max_eq_left h₁,max_eq_right (neg_nonpos.mpr h₁),
        abs_of_nonpos h₂,max_eq_right h₂,max_eq_left (neg_nonneg.mpr h₂)]
      ring
    · rw [abs_of_nonpos h₁,max_eq_right h₁,max_eq_left (neg_nonneg.mpr h₁),
        abs_of_nonneg h₂,max_eq_left h₂,max_eq_right (neg_nonpos.mpr h₂)]
      ring
    · rw [abs_of_nonpos h₁,max_eq_right h₁,max_eq_left (neg_nonneg.mpr h₁),
        abs_of_nonpos h₂,max_eq_right h₂,max_eq_left (neg_nonneg.mpr h₂)]
      ring
  rw [he,show 4*L=2*L+2*L by ring]
  exact hu.add hv

theorem cost_orient (a : X → ℝ) (b : Y → ℝ) (h : ∀ x y, |a x*b y| ≤ L)
    (hp : 0 ≤ L) (d : Bool) :
    Cost (fun x y => |a x*b y| + orient d (a x*b y)) (4*L) := by
  cases d
  · have hn (x y) : |(-a x)*b y| ≤ L := by rw [neg_mul,abs_neg]; exact h x y
    simpa only [neg_mul,abs_neg,orient,Bool.false_eq_true,ite_false] using
      piece_cost (fun x => -a x) b hn hp
  simpa only [orient,ite_true] using piece_cost a b h hp

def variation (a : I → X → ℝ) (b : I → Y → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ i, |a i x*b i y|

def matching (a : I → X → ℝ) (b : I → Y → ℝ) (d : Bool) (x : X) (y : Y) : ℝ :=
  variation a b x y + orient d (∑ i, a i x*b i y)

theorem matching_cost (a : I → X → ℝ) (b : I → Y → ℝ)
    (h : ∀ x y, variation a b x y ≤ L) (hp : 0 ≤ L) (d : Bool) :
    Cost (matching a b d) (Fintype.card I * (4*L)) := by
  let u := fun i x y => |a i x*b i y| + orient d (a i x*b i y)
  have he : matching a b d = ∑ i, u i := by
    funext x y
    cases d <;> simp [matching,variation,u,sum_add_distrib,orient]
  have hh (i) (x y) : |a i x*b i y| ≤ L :=
    (single_le_sum (f := fun j => |a j x*b j y|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (h x y)
  rw [he]
  simpa only [card_univ] using Cost.total u univ
    (fun i _ => cost_orient (a i) (b i) (hh i) hp d)

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem matching_margin (f : X → Y → Bool) (a : I → X → ℝ) (b : I → Y → ℝ)
    (he : ∀ x y, (∑ i, a i x*b i y) = sign (f x y))
    {B : ℕ} (h : ∀ x y, variation a b x y ≤ (B:ℝ)) :
    Margin f (matching a b) B := by
  intro x y
  have hp : 1 ≤ variation a b x y := by
    have ht := abs_sum_le_sum_abs (fun i => a i x*b i y) univ
    rw [he] at ht
    cases hy : f x y <;> simpa [variation,sign,hy] using ht
  have hh := h x y
  cases hy : f x y <;> simp only [matching,he,hy,sign,orient,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true,neg_neg] <;> constructor
    <;> first | linarith | constructor <;> nlinarith

end LogRank.Positive
