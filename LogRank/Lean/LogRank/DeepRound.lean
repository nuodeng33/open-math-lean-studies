module

public import LogRank.DeepRadius
public import LogRank.LongAlphabet
public import LogRank.LongMask

/-! Trade one power of coefficient budget for a fixed number of short measurements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}



variable {K v a : ℕ} {g : X → Y → Bool}

def LongState (g : X → Y → Bool) (z : X → Z → ℝ) (T : X → Finset Y)
    (b v j a K c : ℕ) : Prop :=
  Fintype.card Z ≤ b^c ∧ (∀ x, (T x).Nonempty) ∧
  (∀ x, en (z x) ≤ allowance b v j) ∧ ∀ x, ∀ y ∈ T x, Represents g z b a K x y

theorem deep_round [Fintype X] (hk : 1 ≤ k) (hkK : k ≤ K)
    (hv : 2^(32768*k^2) ≤ v) (hb : b = v^k) (hr : (Paths.signed g).rank ≤ b^k)
    (hd : 2*K ≤ 2^(3*k)) (ha : 10 ≤ a) (h : LongState g z T b v j a K c) :
    ∃ (V : Type) (_inst : Fintype V) (u : X → V → ℝ) (U : X → Finset Y),
      Counts b (2*k) T U ∧ LongState g u U b v (j+1) (a-1) (4*K) (roundsSize (2*K) (2*k) c) := by
  have room := deep_room hk hv hb
  have h₂ : 2 ≤ b := le_trans (by decide) (room_base room)
  obtain ⟨hz,hT,hrow,hrep⟩ := h
  choose f hh hn using fun x => rank_normalize h₂ (show K ≤ 2*K by omega) x (hrep x)
  have p : ScaledPass z T (smallTests f g b a) b (2*k) c := by
    refine scaled_passes room (by omega : k ≤ 2*k) hr (by have := deep_physical room hd; omega)
      _ hz (test_rank hh) hT ?_ ?_
    · intro x y
      exact testColumn_mass (hn x y).energy ((correction_small g h₂ ha x y).trans (p_small h₂))
    intro x y
    exact Square.quadratic_vanishes z x _ _ (hn x y).degree le_rfl (hn x y).values
  obtain ⟨V,inst,z',e,U,hU,hV,hbound,hp⟩ := p
  refine ⟨V,inst,raised v z',U,hU,hV,hU.pos,allowance_next hk hv hb hrow hbound,?_⟩
  intro x y hy
  have hl := (deep_scale hk hv hb).1
  have hA : 1 ≤ (v:ℝ)^16 :=
    le_trans (by exact_mod_cast (show 1 ≤ 2*k by omega)) hl
  exact deep_lift hk hkK hv hb hd ha (hn x y) e
    (deep_monitor (a := correction g b a) (f := f) room hd hp x y hy hA hl) ((hU x).1 hy)

end LogRank.Rounds
