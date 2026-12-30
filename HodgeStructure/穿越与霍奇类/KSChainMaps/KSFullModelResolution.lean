import KSFullSeriesCompose

namespace KSModel
open KSUnary KSBar KSCap
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)
variable {X : Type} [AddCommGroup X] (U : KSBar.Complex X)

def respects (d : ℕ) (F : ℕ → Word → X) :=
  (∀ p, order p (F p)) ∧ ∀ p w, U.P (F p w) = neg (d+p) • F p w

def boundary (F : ℕ → Word → X) : ℕ → Word → X
  | 0 => fun s => U.d (F 0 s)
  | p+1 => fun s => U.d (F (p+1) s) + U.P (delta p (F p) s)

structure Tensor where
  read : X →+ (M →+ N)
  sign : ∀ x m, B.P (read x m) = read (U.P x) (A.P m)
  diff : ∀ x m, read (U.d x) m =
    B.d (read x m) - B.P (read x (A.P (A.d m)))

variable {A B U}

namespace Tensor
variable (V : Tensor A B U)

def observe (F : ℕ → Word → X) : KSSeries.Array M N :=
  fun p s => V.read (F p s)

theorem converts {d : ℕ} {F : ℕ → Word → X} (k : respects U d F) :
    KSSeries.valid A B d (V.observe F) := by
  refine ⟨fun p s t e => congrArg V.read (k.1 p s t e),?_⟩
  intro p s m
  rw [observe,V.sign,k.2,map_zsmul]
  rfl

theorem byDegree {d : ℕ} {F : ℕ → Word → X} (k : respects U d F) (p : ℕ) (s : Word) :
    V.read (U.d (F p s)) = derive A B (d+p) (V.observe F p) s := by
  apply AddMonoidHom.ext
  intro m
  rw [V.diff,V.sign,A.grade,k.2,map_zsmul]
  rfl

theorem exactDelta {d : ℕ} {F : ℕ → Word → X} (k : respects U d F) (p : ℕ) (s : Word) :
    V.read (U.P (delta p (F p) s)) =
      neg (d+p) • delta p (V.observe F p) s := by
  rw [delta,map_sum,map_sum,delta,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,k.2,map_zsmul,smul_comm]
  rfl

theorem chain {d : ℕ} {F : ℕ → Word → X} (k : respects U d F) :
    V.observe (boundary U F) = KSSeries.diff A B d (V.observe F) := by
  funext p s
  cases p with
  | zero =>
    change V.read (U.d (F 0 s)) = derive A B (d+0) (V.observe F 0) s + 0
    rw [add_zero,V.byDegree k]
  | succ p =>
    change V.read (U.d (F (p+1) s) + U.P (delta p (F p) s)) =
      derive A B (d+(p+1)) (V.observe F (p+1)) s + neg (d+p) • delta p (V.observe F p) s
    rw [map_add,V.byDegree k,V.exactDelta k]

end Tensor

end
end KSModel