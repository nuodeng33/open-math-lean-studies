import BerylParity
import BerylGrades
import BerylSlope
import BerylGrowth
import BerylRatio

namespace KSBeryl
open Finset

def Price (r u : ℕ) : Prop :=
  ∃ (s D N : ℕ), (s ≤ 2*r-1) ∧ ((r-1)*D ≤ 2*(s*u)) ∧
    Nonempty (Ledger N r u D)

theorem no_wedge {r u l k : ℕ}
    (hl : 90 ≤ l) (hk : l < 6*k) (hk' : 2*k ≤ l)
    (hb : l.choose k ≤ u) (hr : 1000 ≤ r)
    (ha : 5*u ≤ 36*l*r) (hp : Price r u) : False := by
  obtain ⟨s,D,N,st,rd,⟨L⟩⟩ := hp
  have hh := slope_scale hr hl (ramification hr st rd) ha
  have cf := slope L.b (show 0 < 58*l by omega) L.total ((sum_square L).trans hh) (sum_price L)
  exact (wedge hl hk hk').not_ge (hb.trans (wedge_limit ha cf))

theorem no_spin {r u l : ℕ} (hl : 89 ≤ l)
    (hb : 2^(l-1) ≤ u) (hr : 1000 ≤ r)
    (ha : u ≤ 8*l*r) (hp : Price r u) : False := by
  obtain ⟨s,D,N,st,rd,⟨L⟩⟩ := hp
  have hh := spin_scale hr hl (ramification hr st rd) ha
  have cf := slope L.b (show 0 < 65*l by omega) L.total ((sum_square L).trans hh) (sum_price L)
  exact (spinor hl).not_ge (hb.trans (spin_limit ha cf))

theorem exclusion {F E : Type} [Field F] [CharZero F] [AddCommGroup E] [Module ℚ E]
    {b : Fin 90 → E} (h : FreeSum b)
    (cases :
      (∃ r u l k : ℕ, 90 ≤ l ∧ l < 6*k ∧ 2*k ≤ l ∧ l.choose k ≤ u ∧
        1000 ≤ r ∧ 5*u ≤ 36*l*r ∧ Price r u)
      ∨ (∃ r u l : ℕ, 89 ≤ l ∧ 2^(l-1) ≤ u ∧ 1000 ≤ r ∧
        u ≤ 8*l*r ∧ Price r u)
      ∨ ∃ (a : ℕ) (μ : E), Test F a μ (b 0+b 1) ∧ Test F a μ (b 2+b 3)) :
    False := by
  rcases cases with ⟨_,_,_,_,hl,hk,hk',hb,hr,ha,hp⟩ |
      ⟨_,_,_,hl,hb,hr,ha,hp⟩ | ⟨_,_,c,d⟩
  · exact no_wedge hl hk hk' hb hr ha hp
  · exact no_spin hl hb hr ha hp
  · exact two_pairs h c d

end KSBeryl