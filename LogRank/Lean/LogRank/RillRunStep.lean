module

public import LogRank.RillRunBudget
public import LogRank.RillRunFit

/-! Pass from one stage to the next using the selected rate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

open WeightToll (bill)
variable [Fintype Z] [Fintype X] {w : Z → ℕ}
    {z : X → Z → ℝ} {T : X → Finset Y} {g : X → Y → Bool}

def Stage (n : ℕ) (f : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
    (B : ℕ) (c : ℝ) (t m K G : ℕ) : Prop :=
  1 ≤ G ∧ RangeOK w G ∧ Width B (charge n B t) w z ∧ (∀ x, (T x).Nonempty) ∧
    (∀ x, en (bill B G w (z x)) ≤ radius n B c t) ∧ ∀ x, ∀ y ∈ T x, Grade.Fits f z w B m K G x y

set_option maxHeartbeats 650000 in
theorem step (h : Plan n p s B k L c) (hi : Grade.RillCap.Inverse n) (hkK : k ≤ K)
    (hr : (Paths.signed g).rank ≤ B^k)
    (hd : 2*K+2*K+1 ≤ B) (ha : Rate n a b) (hin : Allowed n p a t)
    (hm : 10 ≤ m) (hf : 16*a ≤ m+3) (hs : Stage n g z w T B c t m K G) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Ribbon.Counts (B^tally n) (2*k) T U ∧
      Stage n g z' u U B c (t+1) (m-b) (4*K) (grades n*G) := by
  obtain ⟨ha₀,ha',_⟩ := ha.bounds h.large
  have h₂ := h.toParameters.lo
  obtain ⟨hg,hw,hz,hT,hrow,hrep⟩ := hs
  choose F hh hn using fun x => Grade.normalize h₂ x (hrep x)
  have hk := h.order
  have hγ : 1 ≤ 2*(k:ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*k)
  have hp : WeightToll.Pass w (2*G) z T (smallTests F g B m) (2*(k:ℝ)) (1+(2*(k:ℝ))⁻¹)
      (B^a) k (2*k) (charge n B t) (16*n) (L^a) (B^tally n) B := by
    refine Frost.passes h₂ (h.budget ha₀ ha' hr) (by omega) hγ rfl _ (hw.mono (by omega))
      (Slope.change_base h₂ ha₀ hz) (test_rank hh) hT ?_ ?_
    · intro x y
      exact testColumn_mass (hn x y).1.energy
        ((correction_small g h₂ hm x y).trans (p_small h₂))
    intro x y
    exact quadratic (hn x y).2 (hn x y).1
  obtain ⟨V,inst,u,z',e,U,hU,hu,hW,he,hclean⟩ := hp
  have hgrades := grades_large h.large
  have hrange : 2*G ≤ grades n*G := Nat.mul_le_mul_right G (by omega)
  refine ⟨V,inst,u,updated n B G u c z',U,hU,by omega,hu.mono hrange,
    WeightToll.active B G u _ u
      (((h.charged ha' hW).smul (c^(n+2))).smul c) c,hU.pos,
    h.lift_price hg hin hrow he,?_⟩
  intro x y hy
  exact RillRun.refit (F := F) h hi ha hkK hd hm hf (hn x y).1 e hg (hn x y).2 hclean
    hy ((hU x).1 hy)

end LogRank.RillRun
