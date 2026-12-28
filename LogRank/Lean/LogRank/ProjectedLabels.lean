module

public import LogRank.IntrinsicPasses

/-! A common projection at each anchor reduces the span of coefficients to the sign rank. -/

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

theorem normalize_fit (hb : 2 ≤ b) (hk : k ≤ d) (x : X) (y : Y)
    (h : y ∈ T x → Represents g z b m k x y) :
    ∃ f : Key Z d → ℝ, Normalized g z T b m k x y f ∧
      ∀ i, Jet.eval (z i-z x) ⬝ᵥ f =
        (if y ∈ T x then ((b:ℝ)^m)⁻¹ else 0) * (Paths.signed g i y - Paths.signed g x y) := by
  by_cases hy : y ∈ T x
  · obtain ⟨f,hf⟩ := normalize hb hk x y h
    refine ⟨f,hf,fun i => ?_⟩
    rw [ite_eq_left hy,hf.exact_on hy]
  refine ⟨0,⟨fun _ _ => rfl,rfl,by simp [en],fun _ => Or.inl (dotProduct_zero _),
    fun h => (hy h).elim⟩,fun _ => ?_⟩
  rw [ite_eq_right hy,dotProduct_zero,zero_mul]

variable [Fintype X]

theorem rank_normalize (hb : 2 ≤ b) (hk : k ≤ d) (x : X)
    (h : ∀ y ∈ T x, Represents g z b m k x y) :
    ∃ f : Y → Key Z d → ℝ, listRank f ≤ (Paths.signed g).rank ∧
      ∀ y, Normalized g z T b m k x y (f y) := by
  choose f hn he using fun y => normalize_fit hb hk x y (h y)
  let a (y : Y) := if y ∈ T x then ((b:ℝ)^m)⁻¹ else 0
  obtain ⟨u,hu,hfit⟩ := trim_refit z x (Paths.signed g) a f (fun y => (hn y).degree) he
  refine ⟨u,hu,fun y => ?_⟩
  obtain ⟨hd,hc,hz,hv⟩ := hfit y
  refine ⟨hd,hz.trans (hn y).at_zero,le_trans hc (hn y).energy,?_,?_⟩
  · intro i
    rw [hv,← he y i]
    exact (hn y).values i
  intro hy i
  rw [hv,← he y i]
  exact (hn y).exact_on hy i

end LogRank.Rounds
