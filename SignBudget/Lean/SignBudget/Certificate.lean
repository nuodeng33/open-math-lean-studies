module

public import SignBudget.Guard

@[expose] public section

/-!
# The finite certificate and the global positive quotient

All tests in Valid concern integer exponents, rational coefficients, and
univariate polynomial signs. No optimal error or positive-gap input occurs
in Valid. The approximation for a new gap uses only its width.
-/

set_option autoImplicit false
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Certificate

structure Data where
  p : ℕ
  v : ℕ
  w : ℕ
  D : ℕ
  J : ℕ
  r : ℚ
  sample : Fin (J+1) → ℚ

namespace Data
open Bell

def b (d : Data) (j : ℕ) : ℚ :=
  if h : j ≤ d.J then d.sample ⟨j,Nat.lt_succ_of_le h⟩ else 1

def mesh (d : Data) : ℝ := (d.r:ℝ)^d.v

def P (d : Data) : ℚ[X] := block (d.r^d.v) d.D d.J (2*d.D) d.b
def Q (d : Data) : ℚ[X] := block (d.r^d.v) d.D d.J (2*d.D) (fun _ => 1)

def formula (d : Data) (h : ℝ) :=
  h ^ exponent d.v d.w * (aeval h d.P / aeval h d.Q)

def weightFactor (m : ℕ) (d : Data) : ℝ := factor m d.mesh

/-- A finite collection of checks, independent of the requested gap. -/
structure Valid (m : ℕ) (R : ℝ) (d : Data) : Prop where
  slack : 1 < R
  power : 0 < d.p
  denom : 0 < d.v
  exponent_lo : 1 ≤ exponent d.v d.w
  exponent_hi : exponent d.v d.w ≤ (2:ℝ)^m
  moment : mass m d.p ≤ R^(2*d.p)
  spacing : 1 < (d.r:ℝ)
  mesh_slack : weightFactor m d + (d.mesh-1) ≤ R
  positive : 0 < d.D
  separation : 2*weightFactor m d ≤ d.mesh^d.D
  decay : 8*(weightFactor m d)^2 ≤ (d.mesh-1)*d.mesh^d.D
  tests : ∀ j, j ≤ d.J → atNode m d.p d.v d.w R (d.b j) (node d.r j)
  first : safe (line m d.p d.v d.w (d.b d.J)) (node d.r d.J)
  second : safe (line m d.p d.v d.w (d.b d.J / R)) (node d.r d.J)

variable {d : Data} {m : ℕ} {R : ℝ}

theorem node_pow (d : Data) (j : ℕ) : node d.mesh j = node d.r j ^ d.v := by
  simp only [node,mesh,inv_pow,←pow_mul,Nat.mul_comm d.v j]

theorem Valid.mesh_gt (a : Valid m R d) : 1 < d.mesh :=
  one_lt_pow₀ a.spacing a.denom.ne'

theorem Valid.positive_pair (a : Valid m R d) :
    PositivePair ((d.J+1)*(2*d.D)-1) d.P d.Q := by
  have hr : 0 < d.r := by exact_mod_cast (zero_lt_one.trans a.spacing)
  apply block_pair d.D d.J (pow_pos hr _) _ (by have := a.positive; positivity)
  intro j
  by_cases h : j ≤ d.J
  · exact_mod_cast (a.tests j h).1
  simp [b,h]

theorem Valid.samples (a : Valid m R d) (j : ℕ) (hj : j ≤ d.J) :
    (d.b j:ℝ) * node d.mesh j ^ exponent d.v d.w / E m (1-node d.mesh j)
      ∈ Icc (R^2)⁻¹ (R^2) := by
  rw [node_pow]
  exact node_ratio a.power a.denom a.slack a.moment
    (node_pos a.spacing j) (node_le a.spacing j) (a.tests j hj)

theorem Valid.tail (a : Valid m R d) (h : ℝ) (hh : 0 < h) (he : h ≤ node d.mesh d.J) :
    (d.b d.J:ℝ) * h ^ exponent d.v d.w / E m (1-h) ∈ Icc (R^2)⁻¹ (R^2) := by
  let x := h ^ (d.v:ℝ)⁻¹
  have hpos : 0 < x := Real.rpow_pos_of_pos hh _
  have hx : x^d.v = h := Real.rpow_inv_natCast_pow hh.le a.denom.ne'
  have hle : x ≤ node d.r d.J := by
    rw [node_pow] at he
    apply (pow_le_pow_iff_left₀ hpos.le (node_pos a.spacing _).le a.denom.ne').mp
    rwa [hx]
  have hl : lastNode m d.p d.v d.w R (d.b d.J) (node d.r d.J) :=
    ⟨a.tests _ le_rfl,a.first,a.second⟩
  have hs := node_ratio a.power a.denom a.slack a.moment hpos
    (hle.trans (node_le a.spacing d.J)) (hl.all a.power hpos hle)
  rwa [hx] at hs

theorem Valid.sound (a : Valid m R d) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    d.formula h / E m (1-h) ∈ Icc (R^8)⁻¹ (R^8) := by
  have hr := a.mesh_gt
  let K := (R^2)^3 * weightFactor m d * (weightFactor m d + (d.mesh-1))
  have hR := a.slack
  have he := smooth_bound m d.D d.J (b := fun j => (d.b j:ℝ)) a.positive
    hr hh h₁ a.exponent_lo a.exponent_hi (one_le_pow₀ hR.le) (sub_pos.mpr hr)
      a.separation a.decay a.samples a.tail
  have hfe : d.formula h =
      smooth d.mesh h (exponent d.v d.w) d.D d.J (fun j => (d.b j:ℝ)) := by
    unfold formula P Q
    rw [block_ratio d.D d.J _ _ (by have := a.positive; positivity)
      (h := h) rfl hh]
    simp only [smooth,mesh,Rat.cast_pow]
  have hF : 1 ≤ weightFactor m d := factor_le m hr
  have hp : 0 < weightFactor m d := zero_lt_one.trans_le hF
  have hδ : 0 < d.mesh-1 := sub_pos.mpr hr
  have hk : K ≤ R^8 := calc
    K ≤ (R^2)^3 * R * R := by
      have h₂ := a.mesh_slack
      have h₃ : weightFactor m d ≤ R := by linarith
      unfold K
      gcongr
    _ = R^8 := by ring
  rw [hfe]
  exact ⟨((inv_le_inv₀ (by positivity : 0 < R^8) (by unfold K;positivity)).mpr hk).trans
    he.1,he.2.trans hk⟩

end Data
end SignBudget.Certificate
