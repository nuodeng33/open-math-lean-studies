import SymCostColumn

namespace SymCost
open Finset

/-- With m residual copies, choose the two orientations x and y. -/
def Fits (A B m k : ℕ) : Prop :=
  ∃ x y : ℕ, x + y = m ∧ m + 2*A*x ≤ k ∧ m + 2*B*y ≤ k

theorem bounded_height {A m k p : ℕ} {z : ℚ}
    (hl : (m : ℚ) + A * z ≤ k) (hu : k < m + 2*A*(p+1)) :
    z < 2*((p : ℚ)+1) := by
  have ht : (k : ℚ) < (m : ℚ) + 2*(A : ℚ)*((p : ℚ)+1) := by exact_mod_cast hu
  by_contra! hh
  have hw := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg A)
  linarith

theorem gap_cost {A B m k p q : ℕ} (e : p + q + 1 = m)
    (ha : k < m + 2*A*(p+1)) (hb : k < m + 2*B*(q+1))
    (hc : (A+1)*(p+1) + (B+1)*(q+1) ≤ k) : False := by
  have h : m + 2*A*(p+1) + (m+2*B*(q+1)) + 2 =
      2*((A+1)*(p+1) + (B+1)*(q+1)) := by rw [← e]; ring
  omega

theorem round_counts {A B m k : ℕ} (z : ℚ)
    (hp : (m : ℚ) + A*((m : ℚ)-z) ≤ k)
    (hn : (m : ℚ) + B*((m : ℚ)+z) ≤ k)
    (h : ∀ p q : ℕ, 2*(p : ℚ) < m-z → 2*(q : ℚ) < m+z →
      (A+1)*(p+1) + (B+1)*(q+1) ≤ k) :
    Fits A B m k := by
  have hm : m ≤ k := by
    have : (m : ℚ) ≤ k := by
      rcases le_total z 0 with hz | hz
      · linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) A)
          (sub_nonneg.mpr (hz.trans (Nat.cast_nonneg m)))]
      · linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) B)
          (add_nonneg (Nat.cast_nonneg m) hz)]
    exact_mod_cast this
  let p := Nat.findGreatest (fun i => m + 2*A*i ≤ k) m
  have hpm : p ≤ m := Nat.findGreatest_le _
  have hpk : m + 2*A*p ≤ k :=
    Nat.findGreatest_spec (P := fun i => m + 2*A*i ≤ k) (Nat.zero_le m) (by simpa only [mul_zero,add_zero] using hm)
  refine ⟨p,m-p,by omega,hpk,?_⟩
  by_contra! hu
  have hpm' : p+1 ≤ m := by
    by_contra! h'
    rw [show m-p = 0 by omega] at hu
    simp only [mul_zero, add_zero] at hu
    omega
  let q := m-p-1
  have he : p+q+1=m := by unfold q;omega
  have ha : k < m + 2*A*(p+1) := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P := fun i => m + 2*A*i ≤ k)
      (n := m) (show p < p+1 from Nat.lt_succ_self _) hpm')
  have hb : k < m + 2*B*(q+1) := by rw [show q+1=m-p by omega];exact hu
  have hp' := bounded_height hp ha
  have hn' := bounded_height hn hb
  have he' : (p : ℚ) + q + 1 = m := by exact_mod_cast he
  exact gap_cost he ha hb (h p q (by linarith) (by linarith))

variable {n : ℕ}

theorem low_counts {τ : Type*} (s : Finset τ) (P : Finset (Fin n))
    {A B m : ℕ} (hA : #P = A+1) (hB : #Pᶜ = B+1)
    (x : τ → Vec n) (z : τ → ℚ) (a : τ → Fin n)
    (hx : ∀ t ∈ s, Bounded (x t))
    (he : ∀ t ∈ s, ∀ i, i ≠ a t → x t i = z t)
    (hz : ∀ t ∈ s, -1 ≤ z t ∧ z t ≤ 1)
    (hp : ∀ i ∈ P, (m : ℚ) ≤ ∑ t ∈ s, x t i)
    (hn : ∀ i ∈ Pᶜ, (m : ℚ) ≤ ∑ t ∈ s, -x t i) :
    Fits A B m #s := by
  have hplus := many_columns s P m x z a (fun t ht i => (hx t ht i).2) he hz hp
  have hminus := many_columns s Pᶜ m (fun t i => -x t i) (fun t => -z t) a
    (fun t ht i => by linarith [(hx t ht i).1])
    (fun t ht i hi => congrArg Neg.neg (he t ht i hi))
    (fun t ht => by constructor <;> linarith [(hz t ht).1,(hz t ht).2]) hn
  rw [hA,Nat.cast_add,Nat.cast_one] at hplus
  rw [hB,Nat.cast_add,Nat.cast_one,sum_neg_distrib] at hminus
  apply round_counts (∑ t ∈ s, z t)
  · linarith [hplus.1]
  · linarith [hminus.1]
  intro p q hi hj
  have h₁ := many_counts s P a (p+1) (by
    intro i hip
    have hw := hplus.2 i hip
    have hc : (p : ℚ) < (#(s.filter (fun t => a t = i)) : ℚ) := by linarith
    exact_mod_cast (show p < #(s.filter (fun t => a t = i)) by exact_mod_cast hc))
  have h₂ := many_counts s Pᶜ a (q+1) (by
    intro i hin
    have hw := hminus.2 i hin
    have hc : (q : ℚ) < (#(s.filter (fun t => a t = i)) : ℚ) := by linarith
    exact_mod_cast (show q < #(s.filter (fun t => a t = i)) by exact_mod_cast hc))
  rw [hA] at h₁
  simp only [hB, mem_compl] at h₂
  exact (Nat.add_le_add h₁ h₂).trans (card_filter_add_card_filter_not _).le

end SymCost
