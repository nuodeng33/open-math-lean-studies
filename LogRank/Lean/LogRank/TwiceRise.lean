module

public import LogRank.TwiceStep

/-! Three applications suffice because the initial cap is at least twice the input degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X : Type} {m D : ℕ} {δ θ L R ε : ℝ}
variable [Fintype Z] {p v : Key Z d → ℝ}

variable {z : X → Z → ℝ} {x : X} {r : ℝ}

theorem improve (hd : k+k ≤ d) (hm : d ≤ m) (h : k ≤ d) (hk : k ≤ 11)
    (hr : 0 < r) (hr' : r ≤ 1) (hδ : 0 < δ) (hc : δ ≤ r^40/12)
    (hp : DegreeLE p k) (hz : p (empty Z d) = 0) (hn : en p ≤ 1)
    (ha : 0 < θ) (ht : θ ≤ r^300)
    (hq : ∀ v : Key Z d → ℝ, v ∈ positive z x → en v ≤ 1 →
      |NilTest.quad (-θ) (dilate δ p) ⬝ᵥ mix v v| ≤ 2*r^300)
    (hε : r^300 ≤ (1/12:ℝ)^4) {a b : ℕ} (h₁ : 40 ≤ a)
    (h₂ : a+80 = 2*b) (h₃ : b ≤ 75)
    (hb : Ball z x (truncate h (dilate δ p)) (show k ≤ m-k by omega) (r^a)) :
    Ball z x (truncate h (dilate δ p)) (h.trans hm) (r^b) := by
  intro w hw he
  have hh : 2*δ ≤ 1 := by linarith only [hc,pow_le_one₀ hr.le hr' (n := 40)]
  exact price_step hr hr' hδ.le hc h₁ h₂ h₃ (by positivity) le_rfl hε
    (pair_step hd hm h hk hδ hh hp hz hn ha ht hq hb hw he)

theorem triple (hd : k+k ≤ d) (h : k ≤ d) (hk : k ≤ 11)
    (hr : 0 < r) (hr' : r ≤ 1) (hδ : 0 < δ) (hc : δ ≤ r^40/12)
    (hp : DegreeLE p k) (hz : p (empty Z d) = 0) (hn : en p ≤ 1)
    (ha : 0 < θ) (ht : θ ≤ r^300)
    (hq : ∀ v : Key Z d → ℝ, v ∈ positive z x → en v ≤ 1 →
      |NilTest.quad (-θ) (dilate δ p) ⬝ᵥ mix v v| ≤ 2*r^300)
    (hε : r^300 ≤ (1/12:ℝ)^4) :
    Ball z x (truncate h (dilate δ p)) (show k ≤ d+d by omega) (r^75) := by
  apply improve hd (m := d+d) (by omega) h hk hr hr' hδ hc hp hz hn ha ht hq hε
    (a := 70) (by decide) (by decide) (by decide)
  apply improve hd (m := d+d-k) (by omega) h hk hr hr' hδ hc hp hz hn ha ht hq hε
    (a := 60) (by decide) (by decide) (by decide)
  apply improve hd (m := d+d-k-k) (by omega) h hk hr hr' hδ hc hp hz hn ha ht hq hε
    (a := 40) (by decide) (by decide) (by decide)
  have hl : δ ≤ 1 := by linarith only [hc,pow_le_one₀ hr.le hr' (n := 40)]
  exact initial_ball _ _ _ (by positivity) (((truncate_en _ h).trans
    (shrink_one hδ.le hl hn hz)).trans (pow_le_pow_left₀ hδ.le
      (by linarith only [hc,hδ] : δ ≤ r^40) _))

end LogRank.PairTest
