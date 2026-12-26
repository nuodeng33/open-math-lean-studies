module

public import RankCompetition.NR01.Fold

/-! The logarithmic upper bound of Vandaele, Gillis and Glineur.
One additional nonnegative summand resolves a terminal arc of width
three. A terminal arc of width two is free. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
namespace RankCompetition.NR01

variable {I J : Type*} {n : ℕ} {x : I → ℕ} {y : J → ℕ}

theorem terminal_two (hx : ∀ i, x i ≤ 2) (hy : ∀ j, y j ≤ 2)
    (hp : ∀ i j, x i % 2 ≠ y j % 2) : Factors (grid n x y) 0 := by
  apply empty_factors
  intro i j
  have h := hp i j
  have h₁ := hx i
  have h₂ := hy j
  unfold grid entry
  rcases (show x i = y j + 1 ∨ y j = x i + 1 by omega) with he | he
  · rw [he]
    push_cast
    simp
  · rw [he]
    push_cast
    rw [show (x i:ℝ) - (x i + 1) = -1 by ring]
    simp

def tip (x : ℕ) : ℝ := if x = 0 ∨ x = 3 then 1 else 0

theorem terminal_three (hn : 3 ≤ n) (hx : ∀ i, x i ≤ 3) (hy : ∀ j, y j ≤ 3)
    (hp : ∀ i j, x i % 2 ≠ y j % 2) : Factors (grid n x y) 1 := by
  let d := cos (theta n) - cos (3*theta n)
  have ht := positive_step (show 0 < n by omega)
  have hd : 0 ≤ d := by
    apply sub_nonneg.mpr
    apply cos_le_cos_of_nonneg_of_le_pi ht.le _ (by linarith)
    exact (mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ n by exact_mod_cast hn) ht.le).trans_eq
      (full_turn (by omega))
  have hv (t : ℕ) : 0 ≤ tip t := by unfold tip; split <;> norm_num
  refine ⟨fun i _ => d*tip (x i), fun _ j => tip (y j),
    fun _ _ => mul_nonneg hd (hv _), fun _ _ => hv _, ?_⟩
  intro i j
  have h := hp i j
  have h₁ := hx i
  have h₂ := hy j
  simp only [grid, entry, Fin.sum_univ_one]
  generalize x i = u at *
  generalize y j = v at *
  interval_cases u <;> interval_cases v <;> first | omega | norm_num [tip, d, neg_mul]

theorem fold_cost {b r : ℕ}
    (hbase : ∀ (u : I → ℕ) (v : J → ℕ),
      (∀ i, u i ≤ b) → (∀ j, v j ≤ b) → (∀ i j, u i % 2 ≠ v j % 2) →
        Factors (grid n u v) r)
    (hn : 0 < n) (t : ℕ) (hx : ∀ i, x i ≤ b * 2^t ∧ x i ≤ 2*n)
    (hy : ∀ j, y j ≤ b * 2^t ∧ y j ≤ 2*n) (hp : ∀ i j, x i % 2 ≠ y j % 2) :
    Factors (grid n x y) (r+2*t) := by
  induction t generalizing x y with
  | zero =>
    simpa using hbase x y (by simpa using fun i => (hx i).1)
      (by simpa using fun j => (hy j).1) hp
  | succ t ih =>
    let c := min (b*2^t) n
    have hc : c ≤ n := min_le_right _ _
    have hd : c ≤ b*2^t := min_le_left _ _
    have hcut (u : ℕ) (hu : u ≤ b * 2^(t+1) ∧ u ≤ 2*n) : u ≤ 2*c := by
      rw [pow_succ, ← mul_assoc] at hu
      unfold c
      omega
    rw [Nat.mul_succ, ← Nat.add_assoc]
    apply unfold_factor hn hc (fun i => hcut _ (hx i)) (fun j => hcut _ (hy j))
    apply ih
    · intro i
      have h := fold_bound (hcut _ (hx i))
      exact ⟨h.trans hd, h.trans (by omega)⟩
    · intro j
      have h := fold_bound (hcut _ (hy j))
      exact ⟨h.trans hd, h.trans (by omega)⟩
    · exact fun i j => fold_parity c (hp i j)

theorem upper (n : ℕ) (hn : 3 ≤ n) : Factors (slack n) (prediction n) := by
  let k := Nat.clog 2 n
  have hk : 2 ≤ k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega)
  have hpow : n ≤ 2^k := Nat.le_pow_clog (by decide) _
  let u (i : Fin n) := 2*i.val+1
  let v (j : Fin n) := 2*j.val
  have hu (i : Fin n) : u i ≤ 2*n := by unfold u; omega
  have hv (j : Fin n) : v j ≤ 2*n := by unfold v; omega
  have hpar (i j : Fin n) : u i % 2 ≠ v j % 2 := by unfold u v; omega
  change Factors (grid n u v) (if n ≤ 2^(k-1)+2^(k-2) then 2*k-1 else 2*k)
  split
  next hl =>
    have hpow' : 2^(k-1) = 2^(k-2)*2 := by
      rw [← pow_succ, show k-2+1=k-1 by omega]
    have hs : 2*n ≤ 3*2^(k-1) := by omega
    rw [show 2*k-1 = 1+2*(k-1) by omega]
    exact fold_cost (b := 3) (fun _ _ => terminal_three hn) (by omega) (k-1)
      (fun i => ⟨(hu i).trans hs, hu i⟩) (fun j => ⟨(hv j).trans hs, hv j⟩) hpar
  next =>
    rw [show 2*k = 0+2*k by omega]
    exact fold_cost (b := 2) (fun _ _ => terminal_two) (by omega) k
      (fun i => ⟨(hu i).trans (Nat.mul_le_mul_left 2 hpow), hu i⟩)
      (fun j => ⟨(hv j).trans (Nat.mul_le_mul_left 2 hpow), hv j⟩) hpar

end RankCompetition.NR01
