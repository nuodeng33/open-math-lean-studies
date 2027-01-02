module

public import LogRank.KelvinTransfer

/-! Differential and two-time inequalities for scalar free fields. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

open Set
variable {P : ℝ → FieldOf I}

theorem Budget.second_slope (h : Budget M d r T β c ε) (hp : Free M d r T β c P)
    (ht : t ∈ Icc 0 T) (hf : Within d (P t)) :
    ∃ y, HasDerivAt (second d β c P) y t ∧
      load d (fun i => g (β i) t) (warm β c t (P t)) / 2 - 2*ε * second d β c P t ≤ y := by
  have hd := sqMean_slope (a := fun s => warm β c s (P s))
    (u := drive M d r T β c t (warm β c t (P t))) d (fun x => (hp t).coord x)
  exact ⟨_,hd,(h.control t ht).quadratic h.degree h.heat_nn h.heat_le h.small
    (within_warm β c t hf)⟩

theorem Budget.fourth_slope (h : Budget M d r T β c ε) (hp : Free M d r T β c P)
    (ht : t ∈ Icc 0 T) (hf : Within k (P t)) (hk : k+k ≤ d) :
    ∃ y, HasDerivAt (fourth d β c P) y t ∧
      fourthLoad d β c P t / 2 - 8*ε * fourth d β c P t ≤ y :=
  ⟨_,(hp t).square_slope d,(h.control t ht).quartic h.degree h.heat_nn h.heat_le h.small
    (within_warm β c t hf) hk⟩

theorem Budget.second_le (h : Budget M d r T β c ε) (hp : Free M d r T β c P)
    (hf : ∀ t, Within d (P t)) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    second d β c P s ≤ exp (2*ε*(t-s)) * second d β c P t := by
  refine transfer ?_ hs hst ht
  intro u hu
  obtain ⟨y,hy,he⟩ := h.second_slope hp hu (hf u)
  refine ⟨y,hy,?_⟩
  have hn := Driver.load_nn d (fun i => (g_pos (β i) u).le) (warm β c u (P u))
  linarith only [hn,he]

theorem Budget.fourth_le (h : Budget M d r T β c ε) (hp : Free M d r T β c P)
    (hf : ∀ t, Within k (P t)) (hk : k+k ≤ d)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    fourth d β c P s ≤ exp (8*ε*(t-s)) * fourth d β c P t := by
  refine transfer ?_ hs hst ht
  intro u hu
  obtain ⟨y,hy,he⟩ := h.fourth_slope hp hu (hf u) hk
  refine ⟨y,hy,?_⟩
  have hn : 0 ≤ fourthLoad d β c P u := Driver.load_nn _ (fun i => (g_pos _ _).le) _
  linarith only [hn,he]

end LogRank.Kelvin
