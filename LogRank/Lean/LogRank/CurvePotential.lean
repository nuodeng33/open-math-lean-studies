module

public import LogRank.CurveEnergy

/-! A scalar value for a pair of barycenters. It is a supremum
over polynomial curves of unrestricted degree. All logarithmic
losses enter through the first coefficient estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

def Good (L : Set (Vec r)) (p : Vec r) :=
  unit p ∧ ∀ q ∈ L, |dot p q| ≤ 1

def Accept (L : Set (Vec r)) (p : Vec r) (g : Curve r) :=
  coord g 0 = p ∧ ∀ a ∈ Set.Icc (0:ℝ) (1/2), ∀ q ∈ L, |dot (atTime g a) q| ≤ 1

def scale (r : ℕ) := (height r : ℝ)^2

def rate (r : ℕ) := 2*scale r / (2:ℝ)^(height r)

def value (σ : ℝ) (q : Vec r) (g : Curve r) :=
  σ * dot (coord g 1) q - rate r * energy g

def bids (L : Set (Vec r)) (σ : ℝ) (p q : Vec r) :=
  {v : ℝ | ∃ g, Accept L p g ∧ v = value σ q g}

def potential (L : Set (Vec r)) (σ : ℝ) (p q : Vec r) := sSup (bids L σ p q)

theorem scale_nn (r : ℕ) : 0 ≤ scale r := sq_nonneg _

theorem rate_nn (r : ℕ) : 0 ≤ rate r := by unfold rate scale; positivity

theorem charge_rank (r : ℕ) : rate r * r ≤ 2*scale r := by
  have hr : (r:ℝ) ≤ 2^height r := by exact_mod_cast (lt_two_height r).le
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num) (scale_nn _))

theorem flat_accept (hp : Good L p) : Accept L p (flat p) := by
  refine ⟨funext fun i => coeff_C_zero,fun a _ => ?_⟩
  have he : atTime (flat p) a = p := funext fun i => eval_C
  rw [he]
  exact hp.2

theorem max_value (hs : |σ| ≤ 1) (hq : unit q) (hl : q ∈ L) (ha : Accept L p g) :
    value σ q g ≤ 6*scale r := by
  have he := energy_nonneg g
  have hx := bounded_slope (height_pos r) (by positivity : 0 ≤ (energy g + r)/2)
    (probe_bound g hq) (fun a h => by rw [probe_value]; exact ha.2 a h _ hl)
  rw [probe_coeff] at hx
  have hh : σ*dot (coord g 1) q ≤ |dot (coord g 1) q| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_of_le_one_left (abs_nonneg _) hs))
  have hr := charge_rank r
  unfold value
  have hl' : 4*(height r : ℝ)^2*(1+(energy g+r)/2/2^height r) =
      4*scale r + rate r*energy g + rate r*r := by
    unfold rate scale
    ring
  linarith only [hh,hx,hl',hr]

theorem bids_nonempty (hp : Good L p) (q : Vec r) (σ : ℝ) : (bids L σ p q).Nonempty :=
  ⟨_,flat p,flat_accept hp,rfl⟩

theorem bids_bounded (hs : |σ| ≤ 1) (hq : unit q) (hl : q ∈ L) (p : Vec r) :
    BddAbove (bids L σ p q) := by
  refine ⟨6*scale r,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact max_value hs hq hl hg

theorem le_potential (hs : |σ| ≤ 1) (hq : unit q) (hl : q ∈ L) (ha : Accept L p g) :
    value σ q g ≤ potential L σ p q :=
  le_csSup (bids_bounded hs hq hl p) ⟨g,ha,rfl⟩

theorem interval (hs : |σ| ≤ 1) (hp : Good L p) (hq : unit q) (hl : q ∈ L) :
    potential L σ p q ∈ Set.Icc (-2*scale r) (6*scale r) := by
  constructor
  · apply le_trans _ (le_potential hs hq hl (flat_accept hp))
    have hv : dot (coord (flat p) 1) q = 0 := by simp [dot,coord,flat]
    rw [value,hv,mul_zero]
    linarith only [(mul_le_mul_of_nonneg_left (flat_energy hp.1) (rate_nn r)).trans (charge_rank r)]
  apply csSup_le (bids_nonempty hp _ _)
  rintro _ ⟨g,hg,rfl⟩
  exact max_value hs hq hl hg

end LogRank.Saddle
