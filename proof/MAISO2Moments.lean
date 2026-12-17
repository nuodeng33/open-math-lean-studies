module

public import MAISO2Information

@[expose] public section

/-! A real, finite-dimensional replacement for analytic continuation
of the transcript polynomial. Vary response biases affinely along a
unit segment. A signed test on the segment can be controlled in terms
of its low moments, with a (1+O(b²)) cost per observation. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


def moment (w z : I → ℝ) (k : ℕ) := ∑ i, w i * (z i)^k
def energy (w z : I → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), (moment w z k)^2

theorem energy_nonneg (w z : I → ℝ) (n : ℕ) : 0 ≤ energy w z n :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def momentRate (R ζ : ℝ) := 1+(2+8*R^2)*(1-2*ζ)^2

theorem momentRate_ge (R ζ : ℝ) : 1 ≤ momentRate R ζ := le_add_of_nonneg_right (by positivity)

theorem centered_cost (a d x y R ζ : ℝ) (ha : a^2 ≤ 1/4) (hd : d^2 ≤ R^2) :
    2 * ((x/2-(1-2*ζ)*(a*x+d*y))^2 + (x/2+(1-2*ζ)*(a*x+d*y))^2) ≤
      (1+2*(1-2*ζ)^2)*x^2 + 8*R^2*(1-2*ζ)^2*y^2 := by
  have h : 4*(a*x+d*y)^2 ≤ 2*x^2+8*R^2*y^2 := by
    linarith only [sq_nonneg (a*x-d*y),mul_le_mul_of_nonneg_right ha (sq_nonneg x),
      mul_le_mul_of_nonneg_right hd (sq_nonneg y)]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (1-2*ζ))]

theorem energy_step {z p : I → ℝ} {a d R : ℝ} (ha : a^2 ≤ 1/4) (hd : d^2 ≤ R^2)
    (hp : ∀ i, p i = 1/2+(1-2*ζ)*(a+d*z i)) (w : I → ℝ) (n : ℕ) :
    2*(energy (fun i => w i * (1-p i)) z n + energy (fun i => w i * p i) z n)
      ≤ momentRate R ζ * energy w z (n+1) := by
  let X := moment w z
  let A := 1+2*(1-2*ζ)^2
  let B := 8*R^2*(1-2*ζ)^2
  have hs (k : ℕ) :
      2 * (moment (fun i => w i * (1-p i)) z k ^ 2 +
        moment (fun i => w i * p i) z k ^ 2) ≤ A * (X k)^2 + B * (X (k+1))^2 := by
    have hl : moment (fun i => w i * (1-p i)) z k =
        X k/2-(1-2*ζ)*(a*X k+d*X (k+1)) := by
      unfold X moment
      rw [Finset.sum_div,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,
        Finset.mul_sum,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by simp only [hp,pow_succ]; ring)
    have hr : moment (fun i => w i * p i) z k =
        X k/2+(1-2*ζ)*(a*X k+d*X (k+1)) := by
      unfold X moment
      rw [Finset.sum_div,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,
        Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by simp only [hp,pow_succ]; ring)
    rw [hl,hr]
    exact centered_cost _ _ _ _ _ _ ha hd
  have h := Finset.sum_le_sum (s:=Finset.range (n+1)) (fun k _ => hs k)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum] at h
  have hl : (∑ k ∈ Finset.range (n+1), (X k)^2) ≤ energy w z (n+1) := by
    rw [energy,Finset.sum_range_succ _ (n+1)]; exact le_add_of_nonneg_right (sq_nonneg (X (n+1)))
  have hr : (∑ k ∈ Finset.range (n+1), (X (k+1))^2) ≤ energy w z (n+1) := by
    rw [energy,Finset.sum_range_succ' _ (n+1)]; exact le_add_of_nonneg_right (sq_nonneg (X 0))
  apply h.trans
  rw [show momentRate R ζ = A + B by unfold A B momentRate; ring,add_mul A B]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (show 0 ≤ A by unfold A; positivity))
    (mul_le_mul_of_nonneg_left hr (show 0 ≤ B by unfold B; positivity))

#print axioms energy_step

theorem signed_average {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (w : I → ℝ) (f : Ω → I → ℝ)
    (hi : ∀ j, Integrable (fun x => f x j) μ) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ x, (∑ j, w j * f x j)^2 ≤ D) :
    (∑ j, w j * ∫ x, f x j ∂μ)^2 ≤ D := by
  let s := fun x => ∑ j, w j * f x j
  have hs : Integrable s μ := integrable_finsetSum _ (fun j _ => (hi j).const_mul _)
  have hv : ‖∫ x, s x ∂μ‖ ≤ Real.sqrt D := by
    apply (norm_integral_le_integral_norm _).trans
    have ht (x : Ω) : ‖s x‖ ≤ Real.sqrt D := by rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (h x)
    simpa using integral_mono hs.norm (integrable_const _) ht
  have hq := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [Real.sq_sqrt hd,Real.norm_eq_abs,sq_abs] at hq
  unfold s at hq
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)] at hq
  simp_rw [integral_const_mul] at hq
  exact hq

omit [Fintype G] in
theorem Plan.moment_bound (hg : Plan Q K ζ n g) (i : G) (x : Table (K i))
    (π : I → Policy Q) (z : I → ℝ) (R : ℝ)
    (ha : ∀ q, ∃ a d : ℝ, a^2 ≤ 1/4 ∧ d^2 ≤ R^2 ∧
      ∀ j, freqAt ζ (π j) q = 1/2+(1-2*ζ)*(a+d*z j))
    (w : I → ℝ) :
    (∑ j, w j * g (π j) i x)^2 ≤ (momentRate R ζ)^n * energy w z n := by
  have hp : 0 < momentRate R ζ := lt_of_lt_of_le zero_lt_one (momentRate_ge _ _)
  induction hg generalizing w with
  | stop n μ =>
    rw [←Finset.sum_mul,mul_pow]
    have h1 := (E_bound μ i x).1
    have h2 := (E_bound μ i x).2
    have he : (∑ j, w j)^2 ≤ energy w z n := by
      unfold energy
      simpa [moment] using Finset.single_le_sum
        (s:=Finset.range (n+1)) (f:=fun k => (moment w z k)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr (Nat.succ_pos _))
    exact (mul_le_of_le_one_right (sq_nonneg _) (show (E μ i x)^2 ≤ 1 by nlinarith)).trans
      (he.trans (le_mul_of_one_le_left (energy_nonneg _ _ _) (one_le_pow₀ (momentRate_ge _ _))))
  | tape μ g _ hi ih =>
    exact signed_average μ w (fun y j => g y (π j) i x) (fun j => hi (π j) i x)
      (mul_nonneg (pow_nonneg hp.le _) (energy_nonneg _ _ _)) (fun y => ih y w)
  | @ask n q u v _ _ ihl ihr =>
    obtain ⟨a,d,h1,h2,h3⟩ := ha q
    let p := fun j => freqAt ζ (π j) q
    let l := fun j => w j*(1-p j)
    let r := fun j => w j*p j
    have he : (∑ j, w j*((1-p j)*u (π j) i x+p j*v (π j) i x)) =
        (∑ j, l j*u (π j) i x)+(∑ j, r j*v (π j) i x) := by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by unfold l r; ring)
    have hh : 2*(energy l z n + energy r z n) ≤ momentRate R ζ * energy w z (n+1) :=
      energy_step h1 h2 h3 w n
    rw [he,pow_succ (momentRate R ζ)]
    linarith only [ihl l,ihr r,
      mul_le_mul_of_nonneg_left hh (pow_nonneg hp.le n),
      sq_nonneg ((∑ j, l j*u (π j) i x)-(∑ j, r j*v (π j) i x))]

#print axioms Plan.moment_bound

end
end MAIS.O2.Radius
