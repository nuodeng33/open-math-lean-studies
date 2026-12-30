import KSFullActionChain

namespace KSAction
open KSUnary KSBar KSCap Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (a : Δ) (f : M →+ N)

variable {Q : Type} [AddCommGroup Q]
    (g : P →+ Q) (A : KSBar.Complex M) (B : KSBar.Complex N)

theorem natural {F : KSSeries.Array M P} {G : KSSeries.Array N Q}
    (h : compatible f A B) (u : ∀ p, order p (F p)) (v : ∀ p, order p (G p))
    (t : ∀ p s x, g (F p (addAll a s) x) = G p s (f x))
    (k : ℕ) (x : KSBar.Group M) :
    slide a g (KSSeries.total A k F x) =
      KSSeries.total B k G (slide a f x) := by
  rw [KSSeries.evaluated,KSSeries.evaluated,map_sum]
  exact sum_congr rfl fun p _ => capSlide a f A B g h (u p) (v p) (t p) x

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {T : KSBar.Complex X} {S : KSBar.Complex Y}
  {C : KSBar.Complex P} {D : KSBar.Complex Q}
  (K : KSModel.Tensor A C T) (L : KSModel.Tensor B D S)

theorem applies {F : ℕ → Word → X} {G : ℕ → Word → Y} (r : X →+ Y)
    (h : compatible f A B) (u : ∀ p, order p (F p)) (v : ∀ p, order p (G p))
    (t : ∀ p s, r (F p (addAll a s)) = G p s)
    (q : ∀ y x, g (K.read y x) = L.read (r y) (f x))
    (k : ℕ) (x : KSBar.Group M) :
    slide a g (K.realizes k F x) = L.realizes k G (slide a f x) := by
  refine natural a f g A B (F:=K.observe F) (G:=L.observe G) h ?_ ?_ ?_ k x
  · exact fun p s w e => congrArg K.read (u p s w e)
  · exact fun p s w e => congrArg L.read (v p s w e)
  intro p s z
  rw [KSModel.Tensor.observe,KSModel.Tensor.observe,q,t]

end
end KSAction