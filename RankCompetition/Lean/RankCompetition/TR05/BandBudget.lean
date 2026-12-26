module

public import RankCompetition.TR05.BandRoute

/-!
Uniform sufficient conditions in terms of a singled-out mode c,
the complementary projective dimension h and the complementary
ambient dimension M. Rounding is done before any comparison.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable {h M c r d : ℕ}

structure Enough (c h M : ℕ) : Prop where
  rows : 4*h*(c+h) ≤ M
  base : 2*(c+h)*h*(2*h+1) + M ≤ 2*c*M

set_option maxHeartbeats 500000 in
theorem Enough.allocate (e : Enough c h M) (hc : 0 < c) (hh : 0 < h)
    (hr : 2 ≤ r) (ha : r * (c + h) ≤ c * M) :
    ∃ q : ℕ, (r+1)/2 ≤ c*q ∧
      (r+1)/2*2 + q*(2*h-1) ≤ M ∧ (q-1+h)*(2*h+1) < M := by
  let u := (r-1)/(2*c)
  have h₁ : 2*c*u < r := Nat.lt_of_le_of_lt (Nat.mul_div_le (r-1) (2*c)) (by omega)
  have h₂ : r ≤ 2*c*(u+1) := by
    have hm := Nat.mod_add_div (r-1) (2*c)
    have hl := Nat.mod_lt (r-1) (show 0 < 2*c by omega)
    rw [Nat.mul_add,Nat.mul_one]
    unfold u
    omega
  have hp : 0 < c+h := by omega
  have hu : 2*(c+h)*u < M := by
    have he := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₁ hp) ha
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le c)
    convert he using 1
    ring
  have hk : (r+1)/2*2*(c+h) ≤ c*M + (c+h) := by
    have ht := Nat.mul_le_mul_right (c+h) (show (r+1)/2 * 2 ≤ r+1 by omega)
    rw [Nat.add_mul,one_mul] at ht
    omega
  refine ⟨u+1,by rw [mul_assoc] at h₂;omega,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(c+h) by omega)
    have hl := Nat.mul_le_mul_right (2*h-1) hu.le
    have hw := e.rows
    obtain ⟨x,hx⟩ : ∃ x : ℕ, h = x+1 := ⟨h-1,by omega⟩
    rw [hx,show 2*(x+1)-1 = 2*x+1 by omega] at hl ⊢
    rw [hx] at hk hw
    nlinarith only [hl,hw,hk]
  rw [Nat.add_sub_cancel]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*(c+h)))
  have ht := Nat.mul_lt_mul_of_pos_right hu (show 0 < 2*h+1 by omega)
  nlinarith only [ht,e.base]

theorem complete {n : Fin d → ℕ} {S : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ S) (hs : 3 ≤ S.card) (hc : 0 < n i) (hh : 0 < height n S)
    (hr : 2 ≤ r) (ha : r * (n i + height n S) ≤ n i * size n S)
    (e : Enough (n i) (height n S) (size n S)) :
    Route n (insert i S) ((r+1)/2) := by
  obtain ⟨q,hq,hb,hm⟩ := e.allocate hc hh hr ha
  exact .lift hi hq hh hb (.start hs hm)

end RankCompetition.TR05.Confluence.Band
