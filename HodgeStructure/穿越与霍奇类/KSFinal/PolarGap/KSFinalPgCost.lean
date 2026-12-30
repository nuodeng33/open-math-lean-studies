import KSFinalPgEnds

namespace KSFinal
namespace PolarGap

variable {g : ℕ}

variable {P : Profile} {R : ℕ}

def price (P : Profile) (d : ℕ) (u v : ℤ) :=
  P.rank*(d+(v-u).toNat)+1

def budget (R d a g : ℕ) := R*(d+R*(a+2*g)+1)+1

theorem price_le (hR : P.rank≤R) {u v : ℤ} (d : ℕ)
    (hh : v-u≤((P.rank*width P g:ℕ):ℤ)+1) :
    price P d u v≤budget R d (P.delay+P.space) g := by
  have hw : (v-u).toNat≤R*width P g+1 := by
    have := Nat.mul_le_mul_right (width P g) hR
    omega
  have he : d+(v-u).toNat≤d+R*width P g+1 := by omega
  exact Nat.add_le_add_right (Nat.mul_le_mul hR he) _

theorem cost (h : dense P g) (hR : P.rank≤R) (d : ℕ) :
    ∃ u v, endpoints P u v ∧ price P d u v≤budget R d (P.delay+P.space) g := by
  obtain ⟨u,v,he,hh⟩ := bracket h
  exact ⟨u,v,he,price_le hR d hh⟩

def limit (R g : ℕ) := 2*R^2*g+1891*R^2+43*R+1

theorem degree (h : dense P g) (hR : P.rank≤R)
    (hd : P.delay=43) (hs : P.space=1848) :
    ∃ u v, endpoints P u v ∧ price P 42 u v≤limit R g := by
  have he : budget R 42 (P.delay+P.space) g=limit R g := by rw [hd,hs,budget,limit];ring
  rw [← he]
  exact cost h hR 42

theorem failure (hR : P.rank≤R) (hd : P.delay=43) (hs : P.space=1848)
    (hn : ∀ u v,endpoints P u v→limit R g<price P 42 u v) :
    ∃ t : ℤ,∀ u,t≤u→u≤t+g→¬P.good u := by
  by_contra! h
  obtain ⟨u,v,he,hh⟩ := degree (P:=P) (g:=g) h hR hd hs
  exact (hn u v he).not_ge hh

end PolarGap
end KSFinal
