module

public import LogRank.SlopeEnergy
public import LogRank.SlopeFit

/-! One stage of the variable precision schedule. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slope

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

variable [Fintype Z] [Fintype X] {w : Z → ℕ}
    {z : X → Z → ℝ} {T : X → Finset Y} {g : X → Y → Bool}

def Ready (f : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
    (B : ℕ) (c : ℝ) (t m K G : ℕ) : Prop :=
  1 ≤ G ∧ RangeOK w G ∧ Width B (charge B t) w z ∧ (∀ x, (T x).Nonempty) ∧
    (∀ x, en (z x) ≤ energy B c t) ∧ ∀ x, ∀ y ∈ T x, Grade.Fits f z w B m K G x y

set_option maxHeartbeats 650000 in
theorem step (h : Settings p s B k c) (hkK : k ≤ K) (hr : (Paths.signed g).rank ≤ B^(34627200*p))
    (hd : 2*K+2*K+1 ≤ B) (ha₀ : 1 ≤ a) (ha : a ≤ 470) (hin : 96*a*p ≤ 6720*p+6*t)
    (hm : 10 ≤ m) (hf : 16*a ≤ m+3) (hs : Ready g z w T B c t m K G) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Ribbon.Counts (B^470) (2*k) T U ∧
      Ready g z' u U B c (t+1) (m-(7*a-3)) (4*K) (8*k*G) := by
  have h₂ := h.toParameters.lo
  obtain ⟨hg,hw,hz,hT,hrow,hrep⟩ := hs
  choose F hh hn using fun x => Grade.normalize h₂ x (hrep x)
  have hk := h.order
  have hγ : 1 ≤ 2*(k:ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*k)
  have hp : Ribbon.Pass w (2*G) z T (smallTests F g B m) (2*(k:ℝ)) (1+(2*(k:ℝ))⁻¹)
      (B^a) (34627200*p) (2*k) (charge B t) := by
    have hbase : B ≤ B^a := Nat.le_self_pow (by omega) _
    have hb := h.toParameters.small.trans hbase
    have hl : 2*(34627200*p)+2 ≤ B^a := le_trans (by have := h.cap;omega) hbase
    have ht := h.reserve.trans (hbase.trans (Nat.le_self_pow (by decide : 16 ≠ 0) _))
    have he : 2*(34627200*p)+2 ≤ 16*(34627200*p) := by have := h.many;omega
    refine Ribbon.passes_of_power hb hl he ht
      (hr.trans (Nat.pow_le_pow_left hbase _)) (by omega) hγ rfl _ (hw.mono (by omega))
      (change_base h₂ ha₀ hz) (test_rank hh) hT ?_ ?_
    · intro x y
      exact testColumn_mass (hn x y).1.energy
        ((correction_small g h₂ hm x y).trans (p_small h₂))
    intro x y
    exact quadratic (hn x y).2 (hn x y).1
  obtain ⟨V,inst,u,z',e,U,hU,hu,hW,he,hclean⟩ := hp
  have hrange : 2*G ≤ 8*k*G := Nat.mul_le_mul_right G (by omega)
  refine ⟨V,inst,u,up k c z',U,keep h ha hU,by omega,hu.mono hrange,
    (((charged h ha hW).smul (c^1002)).smul ((2*(k:ℝ))^2)).smul c,hU.pos,
    lift_price h hin hrow he,?_⟩
  intro x y hy
  exact Slope.refit (F := F) h ha₀ ha hkK hd hm hf (hn x y).1 e hu hg (hn x y).2 hclean
    hy ((hU x).1 hy)

end LogRank.Slope
