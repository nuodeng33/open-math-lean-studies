module

public import RankCompetition.TR05.BandBudget

/-!
The two row requirements propagate through a whole interval of
complementary dimensions. The only auxiliary estimate bounds the
finite difference of the cubic, using the largest permitted increment.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block
namespace Envelope

variable {c h M b t d : ℕ} {S : Finset (Fin d)} {n a : Fin d → ℕ}

def cubic (c h : ℕ) := 2*h*(c+h)*(2*h+1)

def slope (c h u : ℕ) :=
  2*(6*h^2 + (4*c+2)*h + c + (6*h+2*c+1)*u + 2*u^2)

theorem slope_bound {u : ℕ} (ht : t ≤ u) :
    cubic c (h+t) ≤ cubic c h + t*slope c h u := by
  have he : cubic c (h+t) = cubic c h + t*slope c h t := by unfold cubic slope;ring
  rw [he]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold slope
  gcongr

theorem slope_next {u : ℕ} (hh : 2*b ≤ h) (ht : t ≤ u) :
    b*slope c (h+t) u ≤ (b+t)*slope c h u := by
  have he : slope c (h+t) u = slope c h u + 2*t*(12*h+4*c+2+6*u+6*t) := by
    unfold slope; ring
  have hw : 2*b*(12*h+4*c+2+6*u+6*t) ≤ slope c h u := by
    unfold slope
    nlinarith only [Nat.mul_le_mul_left (6*h+4*c+2+6*u) hh, Nat.mul_le_mul_left (6*b) ht,
      Nat.zero_le c,Nat.zero_le (u^2),Nat.zero_le ((2*c+1)*u)]
  rw [he]
  nlinarith only [Nat.mul_le_mul_left t hw]

theorem rows_next (hh : 2*b ≤ h) (ht : t ≤ c) :
    b*(4*(h+t)*(c+(h+t))) ≤ (b+t)*(4*h*(c+h)) := by
  have hw : b*(c+2*h+t) ≤ h*(c+h) := by
    nlinarith only [Nat.mul_le_mul_right (c+h) hh,Nat.mul_le_mul_left b ht]
  nlinarith only [Nat.mul_le_mul_left t hw]

structure Pack (c b h M : ℕ) : Prop where
  tall : 2*b ≤ h
  rows : 4*h*(c+h) ≤ M
  base : cubic c h ≤ (2*c-1)*M
  diff : b*slope c h (c-b) ≤ (2*c-1)*M

theorem Pack.enough (e : Pack c b h M) (hc : 1 ≤ c) : Enough c h M := by
  refine ⟨e.rows,?_⟩
  have he : (2*c-1)*M+M = 2*c*M := by
    rw [← Nat.succ_mul,show (2*c-1).succ=2*c by omega]
  have hw := e.base
  unfold cubic at hw
  nlinarith only [hw,he]

theorem Pack.next {N : ℕ} (e : Pack c b h M) (hb : 0 < b)
    (ht : b+t ≤ c) (he : b*N = (b+t)*M) :
    Pack c b (h+t) N := by
  have hm : b*((2*c-1)*N) = (b+t)*((2*c-1)*M) := by
    rw [mul_left_comm,he,mul_left_comm]
  have hu : t ≤ c-b := by omega
  refine ⟨e.tall.trans (Nat.le_add_right _ _),?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hb
    rw [he]
    exact (rows_next e.tall (by omega : t ≤ c)).trans (Nat.mul_le_mul_left _ e.rows)
  · apply le_of_mul_le_mul_left _ hb
    rw [hm]
    refine (Nat.mul_le_mul_left _ (slope_bound hu)).trans ?_
    nlinarith only [Nat.mul_le_mul_left b e.base,Nat.mul_le_mul_left t e.diff]
  apply le_of_mul_le_mul_left _ hb
  rw [hm]
  refine (Nat.mul_le_mul_left b (slope_next e.tall hu)).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ e.diff

end Envelope

end RankCompetition.TR05.Confluence.Band
