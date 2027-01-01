import CaErase

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]
variable (D : Data ι V A K)

def minor {B : Type} [AddCommGroup B] [Module K B]
    (b : V → V → K) (w : V) (f : List V → B) (x : List V) : List V → B
  | [] => 0
  | v::l => b w v • f (x ++ l) - minor b w f (x ++ [v]) l

def pf (b : V → V → K) : ℕ → List V → K
  | 0, [] => 1
  | 0, _::_ => 0
  | _+1, [] => 0
  | n+1, w::l => minor b w (pf b n) [] l

theorem scalar_minor (b : V → V → K) (w : V) (f : List V → K)
    (x : List V) (c : K) (l : List V) :
    minor b w (fun y => f y * c) x l = minor b w f x l * c := by
  induction l generalizing x with
  | nil => simp only [minor,zero_mul]
  | cons v l ih =>
    rw [minor,minor,ih,sub_mul,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem odd_minor (s : Finset ι) (w v : V) (x l : List V) :
    ∑ i ∈ s, D.odd v i * minor D.pair w (letters D (s.erase i)) x l =
        minor D.pair w (letters D s) (v :: x) l := by
  induction l generalizing x with
  | nil => simp [minor]
  | cons u l ih =>
    simp only [minor, mul_sub, mul_smul_comm, Finset.sum_sub_distrib,
      ← Finset.smul_sum, List.cons_append, letters_cons D s v, ih]

end CanonicalRows
