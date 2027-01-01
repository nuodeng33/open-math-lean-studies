import CaScale

namespace CanonicalRows

variable {ι κ V W A B K : Type} [DecidableEq ι] [DecidableEq κ] [Ring A] [Ring B] [Field K]
    [Algebra K A] [Algebra K B]

structure Model (ι V A K : Type) [DecidableEq ι] [Ring A] [Field K] [Algebra K A] extends
    Data ι V A K where
  genusLess : ℕ
  sites : Finset ι
  card : sites.card = 2*genusLess
  test : A →ₗ[K] K
  zero : Reads toData sites test
  degree : test (points toData sites ^ genusLess) = sites.card.factorial

variable (X : Model ι V A K)

def measure (t : ℕ) (l : List V) := entry X.toData X.sites X.test t l

theorem compute [CharZero K] (t n : ℕ) (l : List V)
    (len : l.length = 2*n) (sz : t+n=X.genusLess) :
    measure X t l = (t.factorial : K) * (-1)^n * pf X.pair n l := by
  apply formula X.toData X.sites X.test X.zero n t l len
  · rw [X.card]; omega
  · rw [sz]; exact X.degree

end CanonicalRows
