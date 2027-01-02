import BoxCore
import Mathlib.Data.Rat.Lemmas

namespace KSBox

/-- Fixed traces before any integrality assertion. The two lines are the
    contributions from one trivial and one sign character on a single x=0
    suspension. -/
structure Transfer (S : ℤ → Prop) where
  D : ℕ → Type
  L : (b : ℕ) → D b → Word b → ℚ
  base : ∀ a, ∃ z : ℤ, S z ∧ L 0 a () = z
  step : ∀ b a, ∃ u v : D b, ∀ g,
    L (b+1) a (false,g) = L b u g + L b v g ∧
    L (b+1) a (true,g) = 2 * (L b u g - L b v g)

variable {S : ℤ → Prop}

def glue (b : ℕ) (u v : Word b → ℤ) (p : Word (b+1)) : ℤ :=
  if p.1 then v p.2 else u p.2

theorem glue_mem (b : ℕ) (u v : Word b → ℤ) (hu : ∀ p, S (u p)) (hv : ∀ p, S (v p))
    (p : Word (b+1)) : S (glue b u v p) := by
  unfold glue
  split
  · apply hv
  · apply hu

theorem realize (T : Transfer S) (b : ℕ) (a : T.D b) :
    ∃ v : Word b → ℤ, (∀ p, S (v p)) ∧ ∀ g, T.L b a g = (fixed b v g : ℚ) := by
  induction b with
  | zero =>
    obtain ⟨z,hz,e⟩ := T.base a
    refine ⟨fun _ => z, fun _ => hz, fun g => ?_⟩
    cases g
    simpa [fixed,cost,raw,total,sign] using e
  | succ b ih =>
    obtain ⟨x,y,h⟩ := T.step b a
    obtain ⟨u,hu,hx⟩ := ih x
    obtain ⟨v,hv,hy⟩ := ih y
    refine ⟨glue b u v, glue_mem b u v hu hv, fun g => ?_⟩
    obtain ⟨bit,g⟩ := g
    have hl : left b (glue b u v) = u := rfl
    have hr : right b (glue b u v) = v := rfl
    cases bit with
    | false => rw [(h g).1,hx,hy,nextPos,hl,hr,Int.cast_add]
    | true =>
      rw [(h g).2,hx,hy,nextNeg,hl,hr,Int.cast_mul,Int.cast_sub]
      simp

end KSBox