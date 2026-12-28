module

public import LogRank.TagPromote
public import LogRank.TagLimit

/-! Strict slack by homogeneous scaling of both the column and its correction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z] {p : Key Z d → ℝ} {a : ℝ} {T : Finset ℕ}

theorem scale_quad (p : Key Z d → ℝ) (θ c : ℝ) :
    quad (-(c*θ)) (c • p) = (c^2) • quad (-θ) p := by
  have he : Moment.tens (c • p) (c • p) = (c^2) • Moment.tens p p := by
    funext i
    simp only [Moment.tens,Pi.smul_apply,smul_eq_mul]
    ring
  rw [quad,quad,concat,concat,he,mulVec_smul,smul_add,smul_smul,smul_smul,
    show -(c*θ)*c = c^2*(-θ) by ring]

theorem scale_residue (p : Key Z d → ℝ) (θ L c : ℝ) :
    residue L (c*θ) (c • p) = (c^2) • residue L θ p := by
  rw [residue,residue,mulVec_smul,scale_quad]

theorem scale_read (H : Op Z d) (q : Key Z d → ℝ) (c : ℝ) (l : ℕ) :
    en (Square.read H (c • q) l) = c^2 * en (Square.read H q l) := by
  rw [← Square.en_factor]
  congr 1
  funext y
  exact smul_dotProduct c q _

def Observed (T : Finset ℕ) (z : X → Z → ℝ) (x : X) (q : Key Z d → ℝ) (ε : ℝ) :=
  ∀ l ∈ T, ∀ H : Op Z d, Moment.Contractive H →
    (∀ i, H.col i ∈ positive z x) →
    en (Square.read H q l) ≤ ε^2*(1+Angle.mass H)

theorem Observed.strict {x : X} {z : X → Z → ℝ} (h : Observed T z x (residue L θ p) ε)
    (he : 0 < ε) (ha : 0 < a) (ha' : a < 1) :
    ∀ l ∈ T, ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive z x) →
      en (Square.read H (residue L (a*θ) (a • p)) l) < ε^2*(1+Angle.mass H) := by
  intro l hl H hc hm
  rw [scale_residue,scale_read]
  have hn : 0 < 1 + Angle.mass H := add_pos_of_pos_of_nonneg zero_lt_one (Angle.mass_nn H)
  exact (mul_le_mul_of_nonneg_left (h l hl H hc hm) (sq_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left (by positivity) (pow_lt_one₀ (sq_nonneg _)
      (pow_lt_one₀ ha.le ha' (by decide)) (by decide)))

end LogRank.NilTest
