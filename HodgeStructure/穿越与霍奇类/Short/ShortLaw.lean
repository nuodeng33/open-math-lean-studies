import ShortRankOne

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {τ : Type*} [Fintype τ] {F : Type*} {Q : Matrix ι ι ℤ}

open TiltChoice
def clear (W : F → ι → ℝ) (Q : Matrix ι ι ℤ) : Prop :=
  (toR Q).IsSymm ∧ (∃ u : F, Around (toR Q) (W u)) ∧ ∀ u, cost (toR Q) (W u) = 0

def missed (W : F → ι → ℝ) (z : ι → ℤ) := ∀ u, castVec z ⬝ᵥ W u = 0

variable {W : F → ι → ℝ} {z : ι → ℤ}

omit [DecidableEq ι] in
theorem outer_clear [Nonempty F] (hm : missed W z) : clear W (outer z) := by
  obtain ⟨u⟩ := ‹Nonempty F›
  refine ⟨outer_symm z, ⟨u,worldwide (fun x => by rw [square]; positivity) _⟩,fun t => ?_⟩
  rw [square,hm t,zero_pow (by decide)]

theorem extract (A : Matrix τ ι ℝ) (hs : clear W Q) (hn : Q ≠ 0) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ missed W z ∧
      (A *ᵥ castVec z) ⬝ᵥ (A *ᵥ castVec z) ≤ (A * toR Q * Aᵀ).trace := by
  obtain ⟨h,⟨i,hi⟩,he⟩ := hs
  have hp := certify h hi (he i)
  obtain ⟨v,hv,hw,hl⟩ := witness A hp hn
  exact ⟨v,hv,fun j => hw _
    (radical h (worldwide (full_nonneg hi (he i)) _) (he j)),hl⟩

theorem sharp_law [Nonempty F] (A : Matrix τ ι ℝ) (W : F → ι → ℝ) (R : ℝ) :
    (∀ Q : Matrix ι ι ℤ, clear W Q → (A * toR Q * Aᵀ).trace ≤ R → Q = 0) ↔
    ∀ z : ι → ℤ, z ≠ 0 → missed W z →
      R < (A *ᵥ castVec z) ⬝ᵥ (A *ᵥ castVec z) := by
  constructor
  · intro h z hn hm
    by_contra! hl
    apply outer_ne hn
    apply h _ (outer_clear hm)
    rwa [outer_price]
  · intro h Q hc hp
    by_contra hn
    obtain ⟨z,hz,hm,hl⟩ := extract A hc hn
    exact (h z hz hm).not_ge (hl.trans hp)

theorem sharp_trace [Nonempty F] (W : F → ι → ℝ) (R : ℤ) :
    (∀ Q : Matrix ι ι ℤ, clear W Q → Q.trace ≤ R → Q = 0) ↔
    ∀ z : ι → ℤ, z ≠ 0 → missed W z → R < z ⬝ᵥ z := by
  have he : ∀ Q : Matrix ι ι ℤ, (toR Q).trace = (Q.trace : ℝ) := by
    intro Q
    simp [toR,Matrix.trace]
  have hz : ∀ z : ι → ℤ, castVec z ⬝ᵥ castVec z = ((z ⬝ᵥ z : ℤ) : ℝ) := by
    intro z
    simp [castVec,dotProduct]
  simpa only [one_mul,transpose_one,mul_one,one_mulVec,he,hz,Int.cast_le,Int.cast_lt]
    using sharp_law (1 : Matrix ι ι ℝ) W (R : ℝ)

end
end TestCost
