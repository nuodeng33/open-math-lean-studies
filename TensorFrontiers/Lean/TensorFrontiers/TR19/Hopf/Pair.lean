module

public import TensorFrontiers.TR19.Hopf.Mixed
public import Mathlib.Data.List.OfFn

/-! Two-factor parity specialization via the binomial coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

theorem odd_zero {r s p : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hp : p = r+s-2) (hodd : Odd (p.choose (s-1)))
    (f : (Fin r → ℝ) → (Fin s → ℝ) → Fin p → ℝ)
    (hc : Continuous (Function.uncurry f))
    (hx : ∀ x y, f (-x) y = -f x y)
    (hy : ∀ x y, f x (-y) = -f x y) :
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ f x y = 0 := by
  have hχ : coeff (List.ofFn (fun _ : Fin p => pairChar)) (r-1) (s-1) (1-1) = true := by
    rw [List.ofFn_const]
    have he := coeff_pair (r-1) (s-1)
    rw [show r-1+(s-1)=p by omega,bit_odd hodd] at he
    change coeff (List.replicate p pairChar) (r-1) (s-1) 0 = true
    cases hh : coeff (List.replicate p pairChar) (r-1) (s-1) 0 with
    | true => rfl
    | false =>
      rw [hh,show bit false = 0 from rfl] at he
      exact False.elim (zero_ne_one he)
  have hc' : Continuous (fun u : Domain r s 1 => f u.1 u.2.1) :=
    hc.comp (continuous_fst.prodMk continuous_snd.fst)
  obtain ⟨x,y,_,hn,hm,_,hz⟩ := mixed_zero hr hs (by decide : 0 < 1)
    (fun _ : Fin p => pairChar) (by omega) hχ (fun x y _ => f x y) hc'
    (by intro x y z i; simp [pairChar,hx]) (by intro x y z i; simp [pairChar,hy])
    (by intro x y z i; rfl)
  exact ⟨x,y,hn,hm,hz⟩

end TensorFrontiers.TR19.Hopf
