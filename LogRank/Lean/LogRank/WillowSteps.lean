module

public import LogRank.WillowWidth
public import LogRank.RillRunStep

/-! Run the existing inverse at its original physical precision. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine RillRun
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L W : ℕ}
    {f : X → Y → Bool} {c A : ℝ}

open WeightToll (bill)
variable [Fintype Z] [Fintype X] {w : Z → ℕ}
    {z : X → Z → ℝ} {T : X → Finset Y} {g : X → Y → Bool}

set_option maxHeartbeats 650000 in
theorem advance (hwid : Span n B L W) (h : Plan n p s B k L c) (hi : Grade.RillCap.Inverse n) (hkK : k ≤ K)
    (hr : (Paths.signed g).rank ≤ B^W)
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
      (B^a) W (2*k) (RillRun.charge n B t) (16*n) (L^a) (B^tally n) B := by
    refine Frost.passes h₂ (hwid.budget h ha₀ ha' hr) (by omega) hγ rfl _ (hw.mono (by omega))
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
      (((hwid.charged h ha' hW).smul (c^(n+2))).smul c) c,hU.pos,
    h.lift_price hg hin hrow he,?_⟩
  intro x y hy
  exact RillRun.refit (F := F) h hi ha hkK hd hm hf (hn x y).1 e hg (hn x y).2 hclean
    hy ((hU x).1 hy)

theorem iterate (hwid : Span n B L W) (h : Plan n p s B k L c) (hi : Grade.RillCap.Inverse n) (hr : (Paths.signed g).rank ≤ B^W)
    (hp : Run n p t j m l) (hkK : k ≤ K)
    (hd : lastLength j K + lastLength j K + 1 ≤ B)
    (ht : Stage n g z w T B c t m K G) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Ribbon.Counts (B^tally n) (2*k*j) T U ∧ Stage n g z' u U B c (t+j) l (lastLength j K)
        (grades n^j*G) := by
  induction hp generalizing K G Z T with
  | stop =>
    rw [Nat.mul_zero,pow_zero,one_mul]
    exact ⟨Z,inferInstance,w,z,T,Ribbon.Counts.self ht.2.2.2.1 _,ht⟩
  | @step a b t j m l ha hin hm hf _ ih =>
    have hl : 2*K ≤ lastLength (j+1) K := two_k_le le_rfl
    obtain ⟨V,inst,u,z',U,hc,hs⟩ :=
      advance hwid h hi hkK hr (by omega) ha hin (by omega) hf ht
    rw [Nat.add_sub_cancel] at hs
    rw [lastLength] at hd
    obtain ⟨V',inst',u',z'',U',hc',hs'⟩ := ih (by omega) hd hs
    rw [show t+1+j = t+(j+1) by omega] at hs'
    rw [Nat.mul_succ,Nat.add_comm (2*k*j),pow_succ (grades n) j,Nat.mul_assoc (grades n^j)]
    exact ⟨V',inst',u',z'',U',hc.trans hc',hs'⟩

end LogRank.Willow
