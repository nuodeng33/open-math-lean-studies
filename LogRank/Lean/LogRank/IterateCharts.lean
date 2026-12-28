module

public import LogRank.JointRound

/-! Iterating the simultaneous coefficient improvement a fixed number of times. -/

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


def Allow : ℕ → ℕ → ℕ → ℕ → Prop
  | 0,_,_,_ => True
  | j+1,k,c,b => Budget b k c ∧ Allow j (4*k) (roundsSize (2*k) (2*k) c) b

theorem eventually_allow (j k c : ℕ) : ∀ᶠ b in atTop, Allow j k c b := by
  induction j generalizing k c with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ j ih =>
    filter_upwards [eventually_budget k c,ih (4*k) (roundsSize (2*k) (2*k) c)]
      with b hb h
    exact ⟨hb,h⟩

theorem last_pos (j : ℕ) (hk : 0 < k) : 0 < lastLength j k := by
  induction j generalizing k with
  | zero => exact hk
  | succ j ih => exact ih (by omega : 0 < 4*k)

variable {g : X → Y → Bool}

theorem iterate (ha : Allow j k c b) (hk : 0 < k) (h : encodes g z T b (j+10) k c) :
    ∃ (V : Type) (_inst : Fintype V) (u : X → V → ℝ) (U : X → Finset Y),
      Counts b (work j k) T U ∧ encodes g u U b 10 (lastLength j k) (liftedSize j k c) := by
  induction j generalizing k c Z T with
  | zero =>
    exact ⟨Z,inferInstance,z,T,Counts.self h.2.1 _,h⟩
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ha
    obtain ⟨V,inst,u,U,hC,hU⟩ := reduce_cost h₁ hk (by omega) h
    rw [show j+1+10-1 = j+10 by omega] at hU
    obtain ⟨V',inst',u',U',hC',hU'⟩ := ih h₂ (by omega) hU
    exact ⟨V',inst',u',U',hC.trans hC',hU'⟩

end LogRank.Rounds
