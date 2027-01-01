module

public import LogRank.RillRunActive
public import LogRank.RillRunFeasible

/-! Round to a multiple of the detector period before starting the exact schedule. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

theorem rounding (hn : 8 ≤ n) (hp : n*period n ≤ p) :
    p*(input n*p) ≤ (period n*(p/period n))*(capacity n*(period n*(p/period n))) := by
  let q := period n*(p/period n)
  have h₀ : 0 < period n := by unfold period; positivity
  have hr : p ≤ q + period n := by
    unfold q
    have hm := Nat.mod_lt p h₀
    have he := Nat.mod_add_div p (period n)
    omega
  have hx : (n-1)*p ≤ n*q := by
    have ht := Nat.mul_le_mul_left n hr
    rw [mul_add] at ht
    rw [Nat.sub_mul,one_mul]
    omega
  have hy := Nat.mul_le_mul_left (256*(n-1)*(n-1)) (Nat.mul_le_mul hx hx)
  have hz := Nat.mul_le_mul_left (256*n^2*(n-1)*q*q) (by omega : n-1 ≤ n+1)
  change p*(input n*p) ≤ q*(capacity n*q)
  unfold input capacity
  apply le_trans _ (hz.trans_eq (by ring))
  exact hy.trans_eq (by ring) |>.trans' (by apply le_of_eq; ring)

theorem before (hn : 8 ≤ n) (hi : Grade.RillCap.Inverse n) : Before n := by
  obtain ⟨m,hm⟩ := feasible hn
  refine ⟨max (n*period n) (period n*m),?_⟩
  intro p s B hp h r hr X Y _ _ _ _ f hf hprice
  obtain ⟨hp₀,hp₁⟩ := max_le_iff.mp hp
  have h₀ : 0 < period n := by unfold period; positivity
  let q := p/period n
  have hq : period n*q ≤ p := Nat.mul_div_le p (period n)
  have hm₀ : m ≤ q := (Nat.le_div_iff_mul_le h₀).mpr (by rw [Nat.mul_comm];exact hp₁)
  have hq₀ : 1 ≤ q := (Nat.le_div_iff_mul_le h₀).mpr (by
    rw [Nat.one_mul]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < n)).trans hp₀)
  have hs : 0 < s := by have := h.two;omega
  have hparams : Parameters (period n*q) s (s^(period n*q)) :=
    ⟨by exact Nat.succ_le_of_lt (by positivity),h.big,(Nat.mul_le_mul_left _ hq).trans h.scale,rfl⟩
  obtain ⟨k,L,c,hc⟩ := hm q s _ hm₀ hparams
  have h' : r+1 ≤ (s^(period n*q))^(capacity n*(period n*q)) := by
    apply hr.trans
    rw [h.power,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hs (rounding hn hp₀)
  exact ⟨_,h.power.symm ▸ Nat.pow_le_pow_right hs hq,hc.ready hi hf h' hprice⟩

end LogRank.RillRun
