module

public import LogRank.OddHalves

/-! Dyadic granularity at ordinary rank cost. Compare the
sign-valued sparsity result of Gopalan, O'Donnell, Servedio,
Shpilka and Wimmer, Testing Fourier Dimensionality and Sparsity,
Theorem 8.1. Here we count support of the 0/1 transform itself. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

theorem Multiple.large (hd : Multiple c d) {x : Bits n} (hx : ¬ (2:ℤ) ∣ c x) :
    2^d ≤ #(support (liftZ c)) := by
  induction d generalizing c x with
  | zero =>
    have hne : c x ≠ 0 := by
      intro hz
      exact hx (by rw [hz]; exact dvd_zero _)
    exact card_pos.mpr ⟨x,by simp [support,liftZ,hne]⟩
  | succ d ih =>
    obtain ⟨y,hy,hy'⟩ := hd.two hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    rw [← split_size c i hi,pow_succ,mul_two]
    exact Nat.add_le_add (ih (hd.part i (y i)) (x:=y) (by simpa only [Walsh.part,ite_true] using hy'))
      (ih (hd.part i (x i)) (x:=x) (by simpa only [Walsh.part,ite_true] using hx))

theorem depth (h : Bits n → Bool) :
    ∃ d, Gran h d ∧ d ≤ Nat.log 2 (bitMatrix (xorTable h)).rank := by
  classical
  have ha : ∃ d, Gran h d := ⟨n,full h⟩
  suffices hu : ∀ d, Gran h d → (∀ e, e < d → ¬Gran h e) →
      d ≤ Nat.log 2 (bitMatrix (xorTable h)).rank from
    ⟨Nat.find ha,Nat.find_spec ha,hu _ (Nat.find_spec ha) (fun _ he => Nat.find_min ha he)⟩
  intro d hd hmin
  cases d with
  | zero => exact Nat.zero_le _
  | succ d =>
    obtain ⟨c,hc⟩ := hd
    have hn : ¬∀ x, (2:ℤ) ∣ c x := fun he =>
      hmin d (Nat.lt_succ_self _) (lower hc he)
    obtain ⟨x,hx⟩ := not_forall.mp hn
    have ht : Multiple c (d+1) := by
      intro y
      refine ⟨if h y then 1 else 0,?_⟩
      rw [hc]
      cases hy : h y <;> simp [values,hy]
    have hh := ht.large hx
    rw [xor_rank,← support_eq hc]
    exact (Nat.le_log_iff_pow_le (by decide) (ne_of_gt
      (lt_of_lt_of_le (Nat.two_pow_pos _) hh))).mpr hh

end LogRank.Walsh
