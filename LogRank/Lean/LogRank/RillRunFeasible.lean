module

public import LogRank.RillRunPlan

/-! All scale requirements hold for sufficiently large multiples of a fixed period. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

private def target (n p : ℕ) :=
  exponent n (size n*p)*(8*(16*n))+2*(16*n)*(8*(16*n))

private theorem depth (hu : 1 ≤ u) :
    MatchScale.height (16*n) (target n (period n*u)) ≤
      MatchScale.height (16*n) (target n (period n))*u := by
  unfold MatchScale.height
  rw [Nat.mul_assoc (MatchScale.length _)]
  apply Nat.mul_le_mul_left
  unfold target exponent
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
  rw [hv]
  ring_nf
  omega

private theorem dial (hn : 8 ≤ n) (hu : 1 ≤ u)
    (hs : (2*(16*n)+28)*(16*n)+16 ≤ s)
    (hd : 2^(MatchScale.height (16*n) (target n (period n))) ≤ s) :
    Frost.Scale (16*n) (exponent n (size n*(period n*u))) (s^(8*(16*n)*u)) := by
  refine ⟨s^u,?_,by omega,?_,?_⟩
  · rw [← pow_mul,Nat.mul_comm u]
  · exact hs.trans (Nat.le_self_pow (by omega) _)
  apply (Nat.pow_le_pow_right (by decide) (depth (n := n) hu)).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left hd _

private def minimum (n : ℕ) : ℝ :=
  max ((2:ℝ)^6400) (max (2^400*((n:ℝ)+1)^6) (2*(size n:ℝ)))

private theorem take_root (hn : 8 ≤ n) (hs : minimum n ^ n ≤ (s:ℝ)) :
    ∃ c : ℝ, minimum n ≤ c ∧ c^n = (s:ℝ) := by
  let c := (s:ℝ)^((1:ℝ)/n)
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hc : c^n = (s:ℝ) := by
    unfold c
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg s),one_div,inv_mul_cancel₀ hn',Real.rpow_one]
  refine ⟨c,?_,hc⟩
  apply le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by unfold c; positivity)
  rw [hc]
  exact hs

theorem feasible (hn : 8 ≤ n) :
    ∃ m, ∀ u s B : ℕ, m ≤ u → Parameters (period n*u) s B →
      ∃ k L c, Plan n (period n*u) s B k L c := by
  obtain ⟨z,hz⟩ := exists_nat_ge (minimum n ^ n)
  refine ⟨max 1 (max (4*n^2) (max z (max ((2*n^2*grades n)^rounds n)
    (max (2^(256*size n)) (max ((2*(16*n)+28)*(16*n)+16)
      (2^(MatchScale.height (16*n) (target n (period n))))))))),?_⟩
  intro u s B hu hp
  let p := period n*u
  have hup : u ≤ p := Nat.le_mul_of_pos_left _ (by unfold period; positivity)
  have hps : p ≤ s := (Nat.le_mul_of_pos_left _ (by decide)).trans hp.scale
  have hs := hu.trans (hup.trans hps)
  simp only [max_le_iff] at hu hs
  obtain ⟨hu₀,hu₁,_⟩ := hu
  obtain ⟨_,_,hsz,hw,hprice,hfloor,hdepth⟩ := hs
  obtain ⟨c,hc,hroot⟩ := take_root hn (hz.trans (Nat.cast_le.mpr hsz))
  rw [minimum,max_le_iff,max_le_iff] at hc
  refine ⟨size n*p,s^(8*(16*n)*u),c,hp,hn,hu₁.trans hup,rfl,?_,hroot,hc.1,hc.2.1,?_,?_,?_,
    dial hn hu₀ hfloor hdepth⟩
  · rw [Nat.cast_mul,← mul_assoc,pow_succ',hroot]
    exact mul_le_mul hc.2.2 (Nat.cast_le.mpr hps) (by positivity)
      ((by positivity : (0:ℝ) ≤ 2^6400).trans hc.1)
  · rw [hp.power,pow_mul]
    exact Nat.pow_le_pow_left hw _
  · rw [hp.power,← Nat.mul_assoc,pow_mul]
    exact Nat.pow_le_pow_left hprice _
  · rw [Nat.cast_pow,← hroot,← pow_mul]
    unfold period
    rw [Nat.mul_assoc n]

end LogRank.RillRun
