module

public import LogRank.BlendLists

/-! Keep the physical horizon k for the moment inversion and the exponent p for the rank throughout the fits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Blend

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression Grade LogRankConjecture
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a p : ℕ}
set_option exponentiation.threshold 70000


variable {g : X → Y → Bool}

theorem advance_split [Fintype X] (hk : 1 ≤ k) (hkK : k ≤ K)
    (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k) (hsu : Support b p) (hr : (Paths.signed g).rank ≤ b^p)
    (hd : 2*K+2*K+1 ≤ b) (ha : 10 ≤ a) (h : State g z w T b v j a K B C) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Counts b (2*k) T U ∧
      State g z' u U b v (j+1) (a-1) (4*K) (8*k*B) (C+stepCost p*(2*k)) := by
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk hv hb)
  obtain ⟨hg,hw,hz,hT,hrow,hrep⟩ := h
  choose f hh hn using fun x => Grade.normalize h₂ x (hrep x)
  have hγ : 1 ≤ 2*(k:ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*k)
  have hs : Pass w (2*B) z T (smallTests f g b a) (2*(k:ℝ)) (1+(2*(k:ℝ))⁻¹)
      b p (2*k) C := by
    refine passes_rank hsu hr (by omega) hγ rfl _ (hw.mono (by omega)) hz
      (test_rank hh) hT ?_ ?_
    · intro x y
      exact testColumn_mass (hn x y).1.energy ((correction_small g h₂ ha x y).trans (p_small h₂))
    intro x y
    exact quadratic (hn x y).2 (hn x y).1
  obtain ⟨V,inst,u,z',e,U,hU,hu,hW,he,hp⟩ := hs
  have hm : 2*B ≤ 8*k*B := Nat.mul_le_mul_right B (by omega)
  refine ⟨V,inst,u,raised v z',U,hU,by omega,hu.mono hm,
    (hW.smul ((v:ℝ)^16)).smul ((v:ℝ)^16),hU.pos,radius_next hk hv hb hrow he,?_⟩
  intro x y hy
  exact refit hk hkK hv hb hd ha (hn x y).1 e hu hg (hn x y).2
    (watch (a := correction g b a) (f := f) hk hv hb hd hp x y hy) ((hU x).1 hy)

variable [Fintype X]

theorem iterate_split (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k)
    (hsu : Support b p) (hr : (Paths.signed g).rank ≤ b^p) (hkK : k ≤ K)
    (hd : lastLength j K + lastLength j K + 1 ≤ b)
    (h : State g z w T b v t (j+10) K B C) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Counts b (2*k*j) T U ∧ State g z' u U b v (t+j) 10 (lastLength j K)
        ((8*k)^j*B) (C+stepCost p*(2*k*j)) := by
  induction j generalizing t K B C Z T with
  | zero =>
    rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero C,pow_zero,one_mul]
    exact ⟨Z,inferInstance,w,z,T,Counts.self h.2.2.2.1 _,h⟩
  | succ j ih =>
    have ht : 2*K ≤ lastLength (j+1) K := two_k_le le_rfl
    obtain ⟨V,inst,u,z',U,hc,hs⟩ := advance_split hk hkK hv hb hsu hr (by omega) (by omega) h
    rw [show j+1+10-1 = j+10 by omega] at hs
    rw [lastLength] at hd
    obtain ⟨V',inst',u',z'',U',hc',hs'⟩ := ih (by omega) hd hs
    rw [show t+1+j = t+(j+1) by omega] at hs'
    rw [Nat.mul_succ,Nat.add_comm (2*k*j),Nat.mul_add (stepCost p),← Nat.add_assoc C,
      pow_succ, Nat.mul_assoc ((8*k)^j)]
    exact ⟨V',inst',u',z'',U',hc.trans hc',hs'⟩

end LogRank.Blend
