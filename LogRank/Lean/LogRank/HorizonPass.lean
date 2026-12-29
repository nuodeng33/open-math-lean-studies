module

public import LogRank.GradePass

/-! The first slot is free for every residual. Each split pays for exactly one further slot. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Grade
open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a : ℕ}
set_option exponentiation.threshold 70000


variable [Fintype L]

theorem measure_one (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X) (H : Matrix (Key Z d) L ℝ)
    (p : Matrix (Key Z d) I ℝ) (hp : E₀ (d := d) w G z x * p = 0)
    (hpos : ∀ i, H.col i ∈ pos w G z x) :
    Square.measure H p 1 = 0 := by
  have he : E₀ (d := d) w G z x * H = H := by
    ext a i
    exact congrFun (E₀_fix w G z x ((pos_mem w G z x).mp (hpos i)).1) a
  have he' : Hᵀ * E₀ (d := d) w G z x = Hᵀ := by
    simpa only [transpose_mul,E₀_symm] using congrArg transpose he
  have hq : Hᵀ*p = 0 := by
    rw [← he',Matrix.mul_assoc,hp,Matrix.mul_zero]
  refine sum_eq_zero fun i _ => ?_
  rw [Square.read_first]
  have hz : Hᵀ *ᵥ p.col i = 0 := by
    funext l
    exact congrArg (fun M : Matrix L I ℝ => M l i) hq
  rw [hz]
  exact zero_dotProduct _

theorem initial_clean (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    Clean (Morph.ident w G z d) P U γ 1 b := by
  intro x y _ A _ H _ hp s hs _
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · rw [Square.measure_zero z x _ _ (ordinary_zero x y (he x y))]
    exact mul_nonneg (slotCost_nn _ _) (Angle.mass_nn _)
  change Square.measure ((1 : Square.Op Z d)ᵀ * (damp Z d A * H)) (P x y) 1 ≤ _
  rw [transpose_one,Matrix.one_mul,measure_one w G z x _ _ (he x y) hp]
  exact mul_nonneg (slotCost_nn _ _) (Angle.mass_nn _)

def Stage (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ) (γ β : ℝ) (b k t C : ℕ) :=
  ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ)
    (e : Morph w G z u z' d) (U : X → Finset Y), Counts b t T U ∧
    RangeOK u G ∧ Width b (C+stepCost k*t) u z' ∧
    (∀ x, en (z' x) ≤ (β^2)^t * (en (z x)+(t:ℝ)*(cutScale (b^16))^2)) ∧
    Clean e P U γ (t+1) b

theorem run (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k) (hr : r ≤ b^k)
    (hg : 1 ≤ G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (t : ℕ) (hw : RangeOK w G) (hz : Width b C w z)
    (hp : spanBound P (r^2+r)) (ht : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    Stage w G z T P γ β b k t C := by
  induction t generalizing C Z I T with
  | zero =>
    exact ⟨Z,inferInstance,w,z,Morph.ident w G z _,T,Counts.self ht _,hw,
      by simpa using hz,by simp,initial_clean he⟩
  | succ t ih =>
    obtain ⟨R,hR,hZ,U,hU,hg'⟩ := select hk (budget_relax hv) hb hr hw hg hz hγ hβ hp ht hu he
    let z₁ := enlarge w G z γ β R (cutScale (b^16))
    let P₁ := remain w G z γ β R (cutScale (b^16)) P
    have hm (x y) : Angle.mass (P₁ x y) ≤ 1 := (remain_mass hγ hβ x y).trans (hu x y)
    have hn (x y) : E₀ (d := d) (next w G) G z₁ x * P₁ x y = 0 := remain_zero x y
    obtain ⟨V,inst,u,z',e,U',hU',hw',hc,hrow,hf⟩ :=
      ih (bounded_next hw hg) hZ (remain_rank hp) hU.pos hm hn
    have htest : Exposed w G z γ β R b P U' := fun x y hy => hg' x y ((hU' x).1 hy)
    refine ⟨V,inst,u,z',_,U',?_,hw',?_,
      next_energy (beta_ge hγ hβ) hR hrow,clean_next hγ (beta_ge hγ hβ) he htest hf⟩
    · simpa only [Nat.add_comm 1] using hU.trans hU'
    rw [Nat.mul_succ,Nat.add_comm (stepCost k*t),← Nat.add_assoc]
    exact hc

end LogRank.Horizon
