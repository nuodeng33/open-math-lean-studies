module

public import LogRank.TagScale
public import LogRank.TagShort

/-! The universal minimum-norm test uses exactly the same two-valued signals. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

/-- With the data translated to the anchor, only minimum-norm fits to a
two-valued signal are admitted. The norm concerns the original polynomial
before damping, as in the normalization step of a round. -/
def CoversMin (T : Finset ℕ) (k d : ℕ) (C : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ) (x : X)
    (p : Key Z d → ℝ) (a L R ε : ℝ),
    z x = 0 → 0 < a → a ≤ ε → ε ≤ 1 → 2*(k:ℝ) ≤ L → (2*(k:ℝ)/L)^k ≤ ε → 1 ≤ R →
    ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2 →
    DegreeLE p k → p (empty Z d) = 0 → en p ≤ 1 → Minimal k z L p →
    (∀ i, Jet.eval (L⁻¹ • z i) ⬝ᵥ p ∈ ({0,a} : Set ℝ)) →
    Observed T z x (residue L a p) ε →
    ∃ g : Key Z (d+d) → ℝ, (∀ i,
        Jet.eval (R • z i) ⬝ᵥ g = Jet.eval (L⁻¹ • z i) ⬝ᵥ p) ∧ en g^2 ≤ C*ε

variable {T : Finset ℕ}

theorem CoversFits.minimal (h : CoversFits T k d C) (hd : 2*k ≤ d) :
    CoversMin T k d C := by
  intro X Z _ _ z x p a L R ε hx ha ho he hl ht hr hs hp hz hn _ hv hw
  let f := fun i (_ : Unit) => decide (Jet.eval (L⁻¹ • z i) ⬝ᵥ p = 0)
  have hfx : f x () = true := by simp [f,hx,eval_zero,one_dot,hz]
  have h₁ (i : X) : Jet.eval (z i - z x) ⬝ᵥ (damp Z d L *ᵥ p) =
      (a/2) * (Paths.signed f i () - Paths.signed f x ()) := by
    rw [hx,sub_zero,raw_scale]
    simp only [Paths.signed,Matrix.of_apply,hfx,ite_true]
    rcases hv i with h0|h0
    · change Jet.eval (L⁻¹ • z i) ⬝ᵥ p = 0 at h0
      simp [f,h0]
    change Jet.eval (L⁻¹ • z i) ⬝ᵥ p = a at h0
    simp [f,h0,ha.ne']
    ring
  have h₂ (i : X) : Jet.eval (z i - z x) ⬝ᵥ residue L a p = 0 := by
    rw [hx,sub_zero,residue_eval hp (by omega)]
    have hi := hv i
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with hu|hu <;> rw [hu] <;> ring
  have hh := h z x f p a L R ε ha ho he hl ht hr hs hp hz hn h₁ h₂
  obtain ⟨g,hg,he'⟩ := hh (by
    intro l h' H hH hpos
    rw [unit_pos] at hpos
    exact hw l h' H hH hpos)
  refine ⟨g,fun i => ?_,he'⟩
  simpa only [hx,sub_zero,raw_scale] using hg i

end LogRank.NilTest
