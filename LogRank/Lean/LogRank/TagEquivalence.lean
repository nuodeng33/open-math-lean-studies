module

public import LogRank.TagStrict

/-! A minimum-norm requirement alone does not change the testing orders or price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable {T : Finset ℕ}

theorem CoversMin.fits (h : CoversMin T k d C) (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    CoversFits T k d C := by
  intro X Z _ _ z x _ p a L R ε ha ho he hl ht hr hs hp hz hn
  dsimp only
  intro _ hzero htest
  let w := fun i => z i - z x
  have hx : w x = 0 := sub_self _
  have ht' : Observed T w x (residue L a p) ε := by
    intro l hmem H hc hpos
    apply htest l hmem H hc
    rw [unit_pos]
    have hpos' : positive (d := d) w x = positive z x := by
      unfold positive
      simp only [hx,sub_zero]
      rfl
    rw [hpos'] at hpos
    exact hpos
  have hval (i) : Jet.eval (L⁻¹ • w i) ⬝ᵥ p ∈ ({0,a} : Set ℝ) := by
    have hv := hzero i
    change Jet.eval (w i) ⬝ᵥ residue L a p = 0 at hv
    rw [residue_eval hp (by omega)] at hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    have hh : (Jet.eval (L⁻¹ • w i) ⬝ᵥ p)*(Jet.eval (L⁻¹ • w i) ⬝ᵥ p - a) = 0 := by
      linarith only [hv]
    exact (mul_eq_zero.mp hh).imp id sub_eq_zero.mp
  refine fit_price_closed (fun i => R • w i) (fun i => Jet.eval (w i) ⬝ᵥ (damp _ d L *ᵥ p)) (C*ε) ?_
  intro c hc hc'
  have hc₀ : c*a ≤ ε := (mul_le_of_le_one_left ha.le hc'.le).trans ho
  have hc₁ : en (c • p) < 1 := by
    rw [en_factor]
    exact (mul_le_of_le_one_right (sq_nonneg _) hn).trans_lt
      (pow_lt_one₀ hc.le hc' (by decide))
  have hc₂ (i) : Jet.eval (L⁻¹ • w i) ⬝ᵥ (c • p) ∈ ({0,c*a} : Set ℝ) := by
    have hv := hval i
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv ⊢
    rw [dotProduct_smul,smul_eq_mul]
    rcases hv with hu|hu <;> simp [hu]
  have hc₃ : DegreeLE (c • p) k :=
    fun u hu => by rw [Pi.smul_apply,hp _ hu,smul_zero]
  obtain ⟨g,hg,hg'⟩ := h.strict hk hd hx (mul_pos hc ha) hc₀ he hl ht hr hs
    hc₃ (by rw [Pi.smul_apply,hz,smul_zero]) hc₁ hc₂ (ht'.strict (ha.trans_le ho) hc hc')
  refine ⟨g,fun i => ?_,hg'⟩
  rw [hg,raw_scale,dotProduct_smul,smul_eq_mul]

theorem minimum_iff (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    CoversMin T k d C ↔ CoversFits T k d C :=
  ⟨fun h => h.fits hk hd,fun h => h.minimal hd⟩

end LogRank.NilTest
