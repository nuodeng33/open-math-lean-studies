module

public import LogRank.MaskError

/-!
The deleted strips are shared by all tested masks in two given
ambient spaces. The priors may be chosen after those spaces.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Masking

open ProductGrowth Relations Unified Exceptional Coupling LogRank.Positive Matrix Finset
variable {X : Type} [Fintype X] {g : X → X → Bool} {H K : ℕ} {A : Finset X}

open scoped Classical in
def supportedPrior (A : Finset X) (x : X) := (if x ∈ A then (A.card:ℝ)⁻¹ else 0)

theorem almost_half (ha : Almost A K) (hk : 2 ≤ K) : Fintype.card X ≤ A.card*2 := by
  have := Nat.mul_le_mul_right (Fintype.card X-A.card) hk
  unfold Almost at ha
  omega

theorem supported [Nonempty X] (ha : Almost A (2^toll H)) (hh : 0 < H) :
    Prior (supportedPrior A) (base H) := by
  classical
  have hk : 2 ≤ 2^toll H := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 0 < toll H by unfold toll; positivity)
  have hx := almost_half ha hk
  have ht : 0 < A.card := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le hx)
  have ht' : 0 < (A.card:ℝ) := by positivity
  have hb := (sizes hh).1
  refine ⟨fun x => ?_,?_,fun x => ?_⟩
  · unfold supportedPrior
    split <;> positivity
  · unfold supportedPrior
    rw [← sum_filter,show univ.filter (fun x => x ∈ A) = A by ext; simp,
      sum_const,nsmul_eq_mul,mul_inv_cancel₀ ht'.ne']
  unfold supportedPrior
  split
  · rw [← div_eq_mul_inv]
    apply (div_le_iff₀ ht').mpr
    exact_mod_cast hx.trans ((Nat.mul_le_mul_left _ hb).trans_eq (Nat.mul_comm _ _))
  rw [mul_zero]
  positivity

def Excludes (g : X → X → Bool) (E F : Space X) (H : ℕ) (w : X → X → ℝ) : Prop :=
  ∀ N : Matrix X X ℝ, space N ≤ E → space Nᵀ ≤ F →
    Encoded (space N) (budget H) → Encoded (space Nᵀ) (budget H) →
    ∀ L : Matrix X X ℝ, Cheap (bitMatrix g) L N (budget H) →
      ∀ x y, w x y ≠ 0 → N x y = 0

def Avoidance (g : X → X → Bool) (H : ℕ) : Prop :=
  ∀ E F : Space X, dim E ≤ 2^capacity H → dim F ≤ 2^capacity H →
    ∃ A D, Almost A (2^toll H) ∧ Almost D (2^toll H) ∧
      ∃ w, Law g H (supportedPrior A) (supportedPrior D) (factor H) w ∧ Heavy g H w ∧
        Excludes g E F H w

theorem avoid [Nonempty X] (hg : Guard g H) (hs : Function.swap g = g) :
    Avoidance g H := by
  intro E F he hf
  obtain ⟨A,D,ha,hd,h⟩ := select hg hs E F he hf
  have hp := supported ha hg.pos
  have hq := supported hd hg.pos
  obtain ⟨w,hw⟩ := all_priors hg hs _ _ hp hq
  refine ⟨A,D,ha,hd,w,hw,law_heavy hg hs hp hq hw,?_⟩
  intro N hn hn' hx hy L hc x y hw'
  have ht := (lt_of_le_of_ne (hw.pos x y) (Ne.symm hw')).trans_le (hw.density x y)
  have hu : x ∈ A := by
    by_contra hz
    simp [supportedPrior,hz] at ht
  have hv : y ∈ D := by
    by_contra hz
    simp [supportedPrior,hz] at ht
  exact blocked h hn hn' hx hy hc x hu y hv

end LogRank.Masking
