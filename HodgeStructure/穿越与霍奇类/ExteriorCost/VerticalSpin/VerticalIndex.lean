import VerticalBudget
import IsoGenus

namespace VerticalSpin
open Module IsotropicSpin

/-- Two or more sections. The first alternative is Clifford index,
the second Riemann--Roch with at most one residual section. -/
def Kind (g c : ℕ) (d : ℤ) (a : ℕ) : Prop :=
  2 ≤ a ∧ ((c : ℤ) ≤ d + 2 - 2*a ∨ (a : ℤ) ≤ d + 2 - g)

theorem degree {g c a : ℕ} {d : ℤ} (hc : 2*c+1 ≤ g) (ha : Kind g c d a) :
    (c : ℤ) ≤ d := by
  unfold Kind at ha
  omega

theorem both {g c a b : ℕ} {d e : ℤ} (hc : 2*c+1 ≤ g)
    (ha : Kind g c d a) (hb : Kind g c e b) (hd : d+e ≤ 2*(g : ℤ)-2) :
    a+b+c ≤ g+1 := by
  have hp := degree hc ha
  have hq := degree hc hb
  unfold Kind at ha hb
  omega

/-- For each pair, the two full subspaces have a common intersection
dimension r. Each smaller subspace has codimension at most one. -/
def Intersection (m l : ℕ) : Prop :=
  ∃ r : ℕ, r ≤ m ∧ l ≤ r+2

def Lines (g c n m l : ℕ) : Prop :=
  ∃ a b : ℕ, ∃ d e : ℤ, Kind g c d a ∧ n ≤ a+b ∧
    (2 ≤ b → Kind g c e b) ∧ d+e ≤ 2*(g : ℤ)-2 ∧
    (n ≤ a+1 → Intersection m l)

theorem index_bound {g c n m l : ℕ}
    (hc : 2*c+1 ≤ g) (hn : 256 ≤ n) (hj : m+128 ≤ l)
    (h : g ≤ 508 → Lines g c n m l) : 255+c ≤ g := by
  by_cases hs : g ≤ 508
  · obtain ⟨a,b,d,e,ha,hab,hb,hd,hi⟩ := h hs
    by_cases hq : 2 ≤ b
    · have := both hc ha (hb hq) hd
      omega
    · obtain ⟨r,hr,ht⟩ := hi (by omega)
      omega
  · omega

variable {K E U W : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W]

theorem cliff {g c : ℕ} {A B D C G H : E →ₗ[K] E}
    {P Q R S : U →ₗ[K] W} {z : K}
    (he : finrank K E = 512)
    (ha : ∀ x, A (A x)=0) (hb : ∀ x, B (B x)=0)
    (hd : DualPair A D) (hc : DualPair B C)
    (hu : Oppose A B) (hv : Oppose A C)
    (hn : z ≠ 0) (hp : ∀ y, G (H y)+H (G y)=z • y)
    (h : dimNull R S ≤ dimNull P Q)
    (hc' : 2*c+1 ≤ g)
    (geo : g ≤ 508 → Lines g c (finrank K (A.prodMap P).ker)
      (dimNull (G.prodMap R) (H.prodMap S)) (dimNull (A.prodMap P) (B.prodMap Q))) :
    255+c ≤ g :=
  index_bound hc' (lower P he ha hd) (jump he ha hb hd hc hu hv hn hp h) geo

end VerticalSpin
