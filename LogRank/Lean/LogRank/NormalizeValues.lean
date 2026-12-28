module

public import LogRank.ExtendWords

/-! A sign difference is either zero or twice the opposite sign. -/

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

def Represents (g : X → Y → Bool) (z : X → Z → ℝ)
    (b m k : ℕ) (x : X) (y : Y) : Prop :=
  ∃ f : Key Z k → ℝ,
    f (empty Z k) = 0 ∧ en f ≤ ((b:ℝ)^m)^2 ∧
    ∀ i, Jet.eval (z i-z x) ⬝ᵥ f = Paths.signed g i y - Paths.signed g x y

def correction (g : X → Y → Bool) (b m : ℕ) (x : X) (y : Y) : ℝ :=
  2 * Paths.signed g x y / (b:ℝ)^m

theorem correction_small (g : X → Y → Bool) (hb : 2 ≤ b) (hm : 10 ≤ m) (x : X) (y : Y) :
    |correction g b m x y| ≤ precision b := by
  apply floor_scale hb hm
  cases he : g x y <;> norm_num [Paths.signed,he]

theorem two_values (g : X → Y → Bool) (b m : ℕ) (x : X) (y : Y) (i : X) :
    let w := ((b:ℝ)^m)⁻¹ * (Paths.signed g i y - Paths.signed g x y)
    w = 0 ∨ w = -correction g b m x y := by
  cases hi : g i y <;> cases hx : g x y <;>
    norm_num [Paths.signed,correction,hi,hx,div_eq_mul_inv,mul_comm]

structure Normalized (g : X → Y → Bool) (z : X → Z → ℝ) (T : X → Finset Y)
    (b m k : ℕ) (x : X) (y : Y) (f : Key Z d → ℝ) : Prop where
  degree : DegreeLE f k
  at_zero : f (empty Z d) = 0
  energy : en f ≤ 1
  values : ∀ i, Jet.eval (z i-z x) ⬝ᵥ f = 0 ∨
    Jet.eval (z i-z x) ⬝ᵥ f = -correction g b m x y
  exact_on : y ∈ T x → ∀ i, Jet.eval (z i-z x) ⬝ᵥ f =
    ((b:ℝ)^m)⁻¹ * (Paths.signed g i y - Paths.signed g x y)

theorem normalize (hb : 2 ≤ b) (hk : k ≤ d)
    (x : X) (y : Y) (h : y ∈ T x → Represents g z b m k x y) :
    ∃ f : Key Z d → ℝ, Normalized g z T b m k x y f := by
  by_cases hy : y ∈ T x
  · obtain ⟨f,hf,he,hv⟩ := h hy
    let f' := ((b:ℝ)^m)⁻¹ • Square.prolong (D := d) f
    have heval (i : X) : Jet.eval (z i-z x) ⬝ᵥ f' =
        ((b:ℝ)^m)⁻¹ * (Paths.signed g i y - Paths.signed g x y) := by
      unfold f'
      rw [dotProduct_smul,smul_eq_mul,prolong_eval hk,hv]
    refine ⟨f',?_,?_,?_,fun i => ?_,fun _ => heval⟩
    · intro w hw
      simp only [f',Pi.smul_apply,prolong_deg d f w hw,smul_zero]
    · have hh : Square.prolong f (empty Z d) = f (empty Z k) :=
        prolong_of hk f (empty Z k)
      simp only [f',Pi.smul_apply,hh,hf,smul_zero]
    · unfold f'
      rw [Square.en_factor,prolong_en hk]
      exact degree_energy he rfl hb
    · rw [heval]
      exact two_values g b m x y i
  exact ⟨0,fun _ _ => rfl,rfl,by simp [en],fun _ => Or.inl (dotProduct_zero _),
    fun h => (hy h).elim⟩

end LogRank.Rounds
