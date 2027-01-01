import CaBasis

namespace CanonicalRows

variable {ι κ V W A B K : Type} [DecidableEq ι] [DecidableEq κ] [Ring A] [Ring B] [Field K]
    [Algebra K A] [Algebra K B]

structure Term (W K : Type) (g : ℕ) where
  c : K
  t : ℕ
  n : ℕ
  word : List W
  len : word.length = 2*n
  size : t+n=g

variable (X : Model ι V A K) (Y : Model κ W B K)

def value : List (Term W K Y.genusLess) → K
  | [] => 0
  | a::l => a.c * measure Y a.t a.word + value l

def paired (F : W → V) (e : K) (x : List V) :
    List (Term W K Y.genusLess) → K
  | [] => 0
  | a::l => a.c * (e^a.t * measure X a.t (x ++ a.word.map F)) + paired F e x l

theorem contract [CharZero K] (F : W → V) (e : K)
    (pair : ∀ w v, X.pair (F w) (F v) = e * Y.pair w v)
    (m : ℕ) (x : List V) (lx : x.length = 2*m) (sx : X.genusLess = m+Y.genusLess)
    (orth : ∀ v ∈ x, ∀ w, X.pair v (F w) = 0)
    (l : List (Term W K Y.genusLess)) :
    paired X Y F e x l = (-1)^m * e^Y.genusLess * pf X.pair m x * value Y l := by
  induction l with
  | nil => simp [paired,value]
  | cons a l ih =>
    rw [paired,value,ih,transport X Y F e pair m x lx sx orth a.t a.n a.word a.len a.size]
    ring

end CanonicalRows
