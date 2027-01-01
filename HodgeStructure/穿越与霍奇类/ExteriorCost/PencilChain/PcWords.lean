import PcPair

namespace PencilChain

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable {L : Submodule K (Module.End K H)} {f : ℕ → Module.End K H}

def ordered (f : ℕ → Module.End K H) : ℕ → Module.End K H
  | 0 => f 0
  | n+1 => ordered f n * f (n+1)

def reverse (f : ℕ → Module.End K H) : ℕ → Module.End K H
  | 0 => f 0
  | n+1 => f (n+1) * reverse f n

theorem kill_ordered (g : Module.End K H) (h : g * f 0 = 0) (i : ℕ) :
    g * ordered f i = 0 := by
  induction i with
  | zero => exact h
  | succ n ih => rw [ordered,← mul_assoc,ih,zero_mul]

theorem kill_reverse (g : Module.End K H) (h : f 0 * g = 0) (i : ℕ) :
    reverse f i * g = 0 := by
  induction i with
  | zero => exact h
  | succ n ih => rw [reverse,mul_assoc,ih,mul_zero]

def Acts (L : Submodule K (Module.End K H)) (g : Module.End K H) :=
  ∀ v ∈ L, (1+g)*v*(1+g) ∈ L

def Signed (L : Submodule K (Module.End K H)) (x y : Module.End K H) :=
  x+y ∈ L ∨ x-y ∈ L

end PencilChain
