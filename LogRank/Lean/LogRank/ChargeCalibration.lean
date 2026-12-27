module

public import LogRank.RankRemainder

/-! Exclude a calibrated error on every pullback using only the
assumptions on the original table at all positive product priors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a : I → ℝ} {c : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

open Correlation

theorem Fits.incompatible (hf : Fits f L) (e : Restrained f b p q H)
    (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q) (hh : 2*L < H) : False := by
  obtain ⟨A,ha,he⟩ := hf b p q hp hq h k
  have ht := e.rigidity hp hq h k hi ha (Nat.cast_le.mpr (by omega))
  have hm : ((L:ℝ) + L) < H := by exact_mod_cast (show L + L < H by omega)
  have hs : (L:ℝ)^2 < ((H:ℝ)-L)^2 :=
    pow_lt_pow_left₀ (by linarith only [hm]) (by positivity) (by decide)
  exact hs.not_ge (ht.trans he)

def penalty (L : ℕ) := Correlation.exponent (128*(L+1)) 1

theorem penalty_eq (L : ℕ) : penalty L = 512*(L+1) := by
  unfold penalty Correlation.exponent
  ring

def UniformTest (f : X → Y → Bool) (L : ℕ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (l : I → X) (r : J → Y) b e,
      ¬ Calibrated (fun i j => f (l i) (r j)) b (128*(L+1)) 1 e

omit [Nonempty X] [Nonempty Y] in
theorem Fits.test (hf : Fits f L) : UniformTest f L := by
  intro I J _ _ _ _ l r b e hh
  have ha : 512 ≤ Correlation.exponent (128*(L+1)) 1 := by
    rw [show Correlation.exponent (128*(L+1)) 1 = _ from penalty_eq L]; omega
  obtain ⟨p,q,he⟩ := quiet hh (by omega)
  have ht : Restrained (fun i j => f (l i) (r j)) b p q (8*L+1) :=
    fun u v => he.ratio ha (by rw [show Correlation.exponent (128*(L+1)) 1 = _ from penalty_eq L]; omega)
  exact (hf.transfer l r).incompatible ht he.best.left he.best.right he.rows he.cols
    (by linarith only [he.kept ha,he.pos]) (by omega)

omit [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J] in
theorem UniformTest.pull (hf : UniformTest f L) (l : I → X) (r : J → Y) :
    UniformTest (fun i j => f (l i) (r j)) L :=
  fun _ _ _ _ _ _ u v => hf _ _ (l ∘ u) (r ∘ v)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem UniformTest.swap (hf : UniformTest f L) :
    UniformTest (Function.swap f) L :=
  fun _ _ _ _ _ _ u v b e h => hf _ _ v u b e h.swap

end LogRank.Signal
