module

public import LogRank.RoundBudget

/-! Reduced coefficient cost, with exact recovery at every original input. -/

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


variable {g : X → Y → Bool}

theorem refit_lift {x : X} {y : Y} {f : Key Z (2*k) → ℝ}
    (hc : Controls b k) (hk : 0 < k) (hm : 10 ≤ m)
    (hn : Normalized g z T b m k x y f)
    (e : Extension z z' (2*k))
    (h : Square.Monitored z' x (concat (e.op *ᵥ f) (e.op *ᵥ f) +
      correction g b m x y • (e.op *ᵥ f)) k (precision b))
    (hy : y ∈ T x) :
    Represents g (fun i => boost b k • z' i) b (m-1) (4*k) x y := by
  obtain ⟨hb,hs,_,hp,_⟩ := hc
  have he := p_pos hb
  have hf : en (e.op *ᵥ f) ≤ 1 := by rw [e.energy]; exact hn.energy
  have hz := (e.at_zero f).trans hn.at_zero
  obtain ⟨v,hv,hval,hcost⟩ := Square.refit_double z' x (by omega) hf hz
    (e.degree hn.degree) le_rfl he (p_small hb) (boost b k) (boost_ge hb k)
    (tail_room hb hk rfl hs) (correction g b m x y)
    (correction_small g hb hm x y) h
  rw [show 4*k = 2*k + 2*k by omega]
  refine ⟨(b:ℝ)^m • v,?_,?_,?_⟩
  · rw [Pi.smul_apply,hv,smul_zero]
  · rw [Square.en_factor]
    exact unscale_energy hb (by omega) (lower_energy hb hp hcost)
  intro i
  rw [← smul_sub,dotProduct_smul,smul_eq_mul,hval,e.eval,hn.exact_on hy]
  exact mul_inv_cancel_left₀ (pow_ne_zero _ (b_pos hb).ne') _

end LogRank.Rounds
