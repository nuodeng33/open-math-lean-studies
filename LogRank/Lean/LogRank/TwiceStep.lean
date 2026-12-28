module

public import LogRank.TwiceExpand
public import LogRank.TwiceSlice
public import LogRank.TwiceBall

/-! The single shared slot uses one shorter moment. The double term needs only its mass bound. -/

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

variable {z : X → Z → ℝ} {x : X} {B r : ℝ}

omit [Fintype Z] in
theorem truncate_shrink (h : k ≤ d) (p : Key Z d → ℝ) (δ : ℝ) :
    truncate h (dilate δ p) = dilate δ (truncate h p) := rfl

theorem single_shared (hd : k+k ≤ d) (hm : d ≤ m) (h : k ≤ d)
    (hk : k ≤ 11) (hδ : 0 < δ) (hδ' : 2*δ ≤ 1) (hz : p (empty Z d) = 0)
    (hn : en p ≤ 1)
    (hb : Ball z x (truncate h (dilate δ p)) (show k ≤ m-k by omega) B)
    {w : Key Z m → ℝ} (hw : w ∈ positive z x) (he : en w ≤ 1) :
    let u := truncate h (dilate δ p)
    let A := joined hd (truncate hm w)
    let N := PairTest.interior u
    let y := truncate h (truncate hm w)
    |u ⬝ᵥ (A *ᵥ (N *ᵥ y))| ≤ 20*δ^2*B := by
  intro u A N y
  have h1 : en (N *ᵥ y) ≤ (4*δ^2)^2 :=
    interior_col hδ.le hδ' ((truncate_en p h).trans hn)
      ((truncate_en _ h).trans ((truncate_en w hm).trans he))
  obtain ⟨w',hw',he',hfit⟩ :=
    moment_slice hd hm h (by omega) z x hw he (N *ᵥ y)
  have hu : u (empty Z k) = 0 := shrink_empty δ hz
  have h2 : en w' ≤ (20*δ^2)^2 := by
    have ht : (k:ℝ) + 1 ≤ 25 := by exact_mod_cast (show k+1 ≤ 25 by omega)
    exact (he'.trans (mul_le_mul ht h1 (en_nn _) (by norm_num))).trans_eq (by ring)
  rw [hfit u hu]
  exact hb.extend (by positivity) hw' h2

private theorem step_numeric {X Y Z : ℝ}
    (hs : 2*X^2 + 4*Y + Z ≤ 3*ε) (hY : |Y| ≤ 20*δ^2*B)
    (hZ : |Z| ≤ 400*δ^4) :
    2*X^2 ≤ 3*ε + 80*δ^2*B + 400*δ^4 := by
  linarith only [hs,(abs_le.mp hY).1,(abs_le.mp hZ).1]

theorem pair_step (hd : k+k ≤ d) (hm : d ≤ m) (h : k ≤ d) (hk : k ≤ 11)
    (hδ : 0 < δ) (hδ' : 2*δ ≤ 1)
    (hp : DegreeLE p k) (hz : p (empty Z d) = 0) (hn : en p ≤ 1)
    (ha : 0 < θ) (ht : θ ≤ ε)
    (hq : ∀ v : Key Z d → ℝ, v ∈ positive z x → en v ≤ 1 →
      |NilTest.quad (-θ) (dilate δ p) ⬝ᵥ mix v v| ≤ 2*ε)
    (hb : Ball z x (truncate h (dilate δ p)) (show k ≤ m-k by omega) B)
    {w : Key Z m → ℝ} (hw : w ∈ positive z x) (he : en w ≤ 1) :
    2*(truncate h (dilate δ p) ⬝ᵥ truncate (h.trans hm) w)^2 ≤
      3*ε + 80*δ^2*B + 400*δ^4 := by
  let v := truncate hm w
  have hv := cut_positive hm hw
  have hen := (truncate_en w hm).trans he
  have hs := square_bound hδ.le hδ' hn hen ht ha (hq _ hv hen)
  have hh := expand_two hd h (shrink_degree δ hp) (shrink_empty δ hz)
    (NilTest.tag_central hv) ((mem_positive _ _).mp hv).2
  have hc := single_shared hd hm h hk hδ hδ' hz hn hb hw he
  have h₁ : (k:ℝ) + 1 ≤ 25 := by exact_mod_cast (show k+1 ≤ 25 by omega)
  have hf := both_bound ((joined_mass hd hen).trans h₁)
    (interior_energy hδ.le hδ' ((truncate_en p h).trans hn))
  dsimp only at hh hc
  change 2*(truncate h (dilate δ p) ⬝ᵥ truncate h v)^2 ≤ _
  rw [truncate_dot h (shrink_degree δ hp) v]
  rw [hh] at hs
  rw [← truncate_shrink] at hf
  exact step_numeric hs hc hf

end LogRank.PairTest
