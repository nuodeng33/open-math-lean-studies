module

public import LogRank.DriftRouteBase
public import LogRank.DriftPass

/-! Carry the old letters and their words through the shared sequence of tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

variable {P : X → Y → Matrix (Key Z d) I ℝ} {R : X → Op Z d}
    {T V₀ : X → Finset Y} {F : X → Y → Matrix (Key Z d) H ℝ}
open WeightToll (bill)
variable {ρ r₀ W₀ : ℕ}

def RoutePass (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ)
    (F : X → Y → Matrix (Key Z d) H ℝ) (β S D τ ξ : ℝ) (b k j c B ρ : ℕ) :=
  ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ)
    (φ : Morph w G z u z' d) (U : Matrix (Key V d) (Key Z d) ℝ)
    (T' : X → Finset Y), Ribbon.Counts b j T T' ∧
    RangeOK u G ∧ Width B (c+(k+6)*j) u z' ∧
    (∀ x, en (bill ρ G u (z' x)) ≤ (β^2)^j *
      (en (bill ρ G w (z x)) + (j:ℝ)*((ρ:ℝ)*S)^2)) ∧
    Frame φ U β j ∧ Route w z u z' U β j ∧ Closed φ U P F T' D τ ξ j

theorem passes_route (h : Ready r₀ W₀ b S τ ξ)
    (hw : RangeOK w G) (hg : 1 ≤ G) (hB : 2 ≤ B) (hρ : 2 ≤ ρ)
    (hz : Width B c w z) (hwid : W₀ ≤ B^k)
    (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (hD : γ ≤ D)
    (j : ℕ) (hr : spanBound P r₀) (ht : ∀ x, (T x).Nonempty)
    (hp : ∀ x y, Angle.mass (P x y) ≤ 1)
    (hf : ∀ x y, Angle.mass (F x y) ≤ 1)
    (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    RoutePass w G z T P F β S D τ ξ b k j c B ρ := by
  induction j generalizing c Z I T with
  | zero =>
    exact ⟨Z,inferInstance,w,z,Morph.ident w G z d,1,T,Ribbon.Counts.self ht _,hw,
      by simpa using hz,by simp,Frame.ident ..,Route.ident ..,start he⟩
  | succ j ih =>
    have hβ₀ := beta_ge hγ hβ
    obtain ⟨R,hR,hZ,T₁,hT,hG⟩ :=
      h.select hw hg hB hz hwid hγ hβ hr ht hp
        (fun x y => (aim_mass (j := j) (F x y) hγ hD hβ₀).trans (hf x y)) he
    let P₁ := remain w G z γ β R S P
    have hm (x y) : Angle.mass (P₁ x y) ≤ 1 :=
      (remain_mass hγ hβ x y).trans (hp x y)
    have hn (x y) : E₀ (d := d) (Grade.next w G) G (enlarge w G z γ β R S) x * P₁ x y = 0 :=
      remain_zero x y
    obtain ⟨V,inst,u,z',φ,U,T',hT',hw',hc,hrow,hφ,hrout,hc'⟩ :=
      ih (bounded_next hw hg) hZ (remain_rank hr) hT.pos hm
        (fun x y => (adv_mass_left (J_contractive Z d) (F x y)).trans (hf x y)) hn
    have htest : Shows w G z γ β S R P (fun x y => aim D γ β j (F x y)) T' τ ξ :=
      fun x y hy => hG x y ((hT' x).1 hy)
    refine ⟨V,inst,u,z',_,_,T',?_,hw',?_,
      WeightToll.next_bound hρ hg hβ₀ hR hrow,hφ.step hβ₀,hrout.step,
      step hφ hγ hβ₀ hD he htest hc'⟩
    · simpa only [Nat.add_comm 1] using hT.trans hT'
    · rw [show c+(k+6)*(j+1) = c+k+6+(k+6)*j by ring]
      exact hc

end LogRank.Drift
