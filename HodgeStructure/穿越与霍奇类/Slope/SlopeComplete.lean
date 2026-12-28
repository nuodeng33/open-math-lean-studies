import SlopeRoot

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

theorem Balance.linear {d w : Seq} {S : Set ℕ} (h : Balance d w S) (hs : S.Nonempty)
    (hz : d 0 = 0) : ∃ B : ℝ, ∀ n, (d n:ℝ) ≤ B*n := by
  let l := sInf S
  obtain ⟨N,hN⟩ := h l (Nat.sInf_mem hs)
  let B := w l + ∑ i ∈ range N, d i
  have hg (n : ℕ) : d n ≤ B*n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n.eq_zero_or_pos with he|he
      · simp [he,hz]
      by_cases hn : N ≤ n
      · by_cases hp : d n = 0
        · simp [hp]
        obtain ⟨i,hi,hi',hi'',hc⟩ := hN n hn (Nat.pos_of_ne_zero hp)
        have hli : l ≤ i := Nat.sInf_le hi
        have ht : n+l-i < n := by omega
        have ha := (ih _ ht).trans (Nat.mul_le_mul_left B (Nat.le_sub_one_of_lt ht))
        have hb : w l ≤ B := Nat.le_add_right _ _
        have hx : B*(n-1)+B = B*n := by
          rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel he]
        omega
      · have hd := single_le_sum (s := range N) (f := d)
          (fun i _ => Nat.zero_le _) (mem_range.mpr (lt_of_not_ge hn))
        have hb : d n ≤ B := hd.trans (Nat.le_add_left _ _)
        exact hb.trans (Nat.le_mul_of_pos_right B he)
  exact ⟨B,fun n => by exact_mod_cast hg n⟩

namespace OrderFn
variable (g : OrderFn K) {f : K⟦X⟧}

theorem pow_order {x : K} (hx : x ≠ 0) (n : ℕ) :
    g.ord (x^n) = (n:ℤ)*g.ord x := by
  induction n with
  | zero => simp [g.one]
  | succ n ih =>
    rw [pow_succ,g.mul (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem center_ge (hf : g.Root f) : g.ge 1 (coeff 0 f) := by
  obtain ⟨m,A,_,ha,he⟩ := hf
  rw [coeff_zero_eq_constantCoeff]
  intro hx
  by_contra! ht
  have hnon : g.ord (constantCoeff f) ≤ 0 := by omega
  have h := congrArg constantCoeff he
  rw [map_pow,map_sum] at h
  have hv : g.ge ((m:ℤ)*g.ord (constantCoeff f)+1) (constantCoeff f ^ m) := by
    rw [h]
    refine g.ge_sum fun i hi => ?_
    have hic := (ha i (mem_range.mp hi)).2
    rw [coeff_zero_eq_constantCoeff] at hic
    rw [map_mul,map_pow]
    have hz : g.ge ((i:ℤ)*g.ord (constantCoeff f)) (constantCoeff f ^ i) :=
      fun _ => (g.pow_order hx _).ge
    apply g.ge_down (g.times hic hz)
    have hi' : (i:ℤ) ≤ m := Int.ofNat_le.mpr (mem_range.mp hi).le
    linarith [mul_le_mul_of_nonpos_right hi' hnon]
  have hh := hv (pow_ne_zero m hx)
  rw [g.pow_order hx] at hh
  omega

theorem starting (hf : g.Root f) : g.poles f 0 = 0 := by
  unfold poles pole
  split
  · rfl
  next hx =>
    have := g.center_ge hf hx
    omega

theorem linear [CharZero K] (hf : g.Root f) :
    ∃ B : ℝ, ∀ n, (g.poles f n:ℝ) ≤ B*n := by
  obtain ⟨N,u,hu,hs,he⟩ := g.equation hf
  obtain ⟨w,hw⟩ := g.recurrence hu he
  exact hw.linear (some_active u hs) (g.starting hf)

/-- No differential equation, linear bound, or slope is given as input. -/
theorem root_line [CharZero K] (hf : g.Root f) (hp : ∃ n, 0 < g.poles f n) :
    ∃ a b H l n : ℕ, 0 < a ∧ 0 < b ∧ b ≤ l ∧ 0 < H ∧
      sSup (rates (g.poles f)) = (a:ℝ)/b ∧ Line (g.poles f) a b H l n :=
  g.rigidity hf (g.starting hf) (g.linear hf) hp

end OrderFn

end PoleSequence
end
