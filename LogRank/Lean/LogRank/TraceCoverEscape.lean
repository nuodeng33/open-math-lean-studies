module

public import LogRank.TraceCoverFailure

/-! A single measured cube forces simultaneous lower bounds against all choices of origin, coordinate prices and affine approximations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

/-- Low rank, short codes and good affine fits all fail on the very same list. -/
def Expensive (t : ℝ) (v : Box (8*m) → Z → ℝ) (d : ℕ) : Prop :=
  (¬ Small t v (2^(2*d))) ∧
  (∀ (w : Z → ℕ) (y : Z → ℝ), Kraft w →
    (d:ℝ) < 8*t*(∑ x, fair (Box (8*m)) x * energy w (v x-y))) ∧
  ∀ a k : ℕ, 0 < k → (a+1)^k ≤ 2^(2*d) → ¬ Near t v a k

variable {v : Box (8*m) → Z → ℝ}

theorem expensive (ht : 0 ≤ t) (hd : 0 < d) (hs : ¬ Small t v (2^(2*d))) :
    Expensive t v d := by
  refine ⟨hs,?_,?_⟩
  · intro w y hw
    by_contra! hb
    have he : d * 2^d ≤ 2^(2*d) := by
      rw [two_mul,pow_add]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have hh := hw.small (z := fun x => v x-y) ht hd he hb
    exact hs (by simpa only [Small,center] using hh)
  intro a k hk ha h
  obtain ⟨P,hP,hr,hl⟩ := h.small ht hk
  exact hs ⟨P,hP,hr.trans ha,hl⟩

omit [Fintype X] [Fintype Y] in
theorem read_cost {P : Fin (8*m) → X} {L : Box (8*m) → Y}
    (hf : ∀ x i, f (P i) (L x) = x i)
    (hm : 3 ≤ m) (hu : 0 < u) (z : Y → Z → ℝ) (e : Box (8*m)) :
    let Q := fun x i => Cheap u (Function.swap f) z (L x) (P i)
    ((8*m:ℕ):ℝ)/62 < misses Q e ∨ Expensive ((5*u:ℕ):ℝ) (z ∘ L) (m-2) := by
  intro Q
  rcases lt_or_ge (((8*m:ℕ):ℝ)/62) (misses Q e) with h|h
  · exact Or.inl h
  apply Or.inr
  apply expensive (by positivity) (by omega)
  refine escape hu (by omega) ?_ h
  intro i x he
  have hh : readBit i = (fun y => signedBit (Function.swap f y (P i))) ∘ L :=
    funext fun w => congrArg signedBit (hf w i).symm
  rw [hh]
  exact (he.cert hu).pull L x

end LogRank.TraceCover
