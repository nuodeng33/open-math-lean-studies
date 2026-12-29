import SlotMoney

noncomputable section
open Finset
namespace SlotCharge

inductive Large : ℝ → ℝ → Prop where
  | fixed {B J : Type} [Fintype B] [Fintype J] [DecidableEq J]
      (entries : B → Finset J) (u v : J → ℕ) (w : ℝ) (f : B → ℝ)
      (hw : 0 ≤ w) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
      (hb : ∀ j, ((univ.filter fun b => j ∈ entries b).card : ℝ) ≤
         16 * (Nat.gcd (u j) (v j):ℝ)^4)
      (hf : ∀ b, Batch (f b) (((entries b).card:ℝ)*w)) :
      Large (∑ b, f b) (∑ j, w * (u j : ℝ)^2 * (v j : ℝ)^2)
  | special {y z w k : ℝ} (hn : 0 ≤ w)
      (hg : (6*w ≤ z ∧ k ≤ 4*w) ∨ 15*w ≤ z)
      (h : 4*y ≤ 3*(16*w + k)) (hk : k ≤ 16*w) : Large y z
  | zero : Large 0 0
  | add {x y u v : ℝ} (a : Large x u) (b : Large y v) : Large (x+y) (u+v)
  | trim {x y u v : ℝ} (a : Large x u) (hx : y ≤ x) (hu : u ≤ v) : Large y v

theorem largeBound {x y : ℝ} (a : Large x y) : 3*x ≤ 8*y := by
  induction a with
  | fixed entries u v w f hw hu hv hb hf =>
    have h := incidence entries (fun j => Nat.gcd (u j) (v j))
      (fun j => w * (u j:ℝ)^2 * (v j:ℝ)^2) w hw hb
      (fun j => gcdPay (u j) (v j) w hw (hu j) (hv j))
    have g := batchBound (combine hf)
    linarith
  | special hn hg h hk =>
    rcases hg with ⟨l,r⟩|l <;> linarith
  | zero => norm_num
  | add _ _ ih jh => linarith
  | trim _ _ _ ih => linarith

theorem largeTransfer {Y P : Type} [Fintype Y] [Fintype P]
    (cost : Y → ℝ) (charge : Y → P → ℝ) (e : P → ℝ)
    (hm : ∀ y, cost y ≤ ∑ p, charge y p)
    (hc : ∀ p, Large (∑ y, charge y p) (e p)) :
    3 * (∑ y, cost y) ≤ 8 * ∑ p, e p := by
  have h := sum_le_sum (s := univ) (fun y _ => hm y)
  rw [sum_comm] at h
  have g := sum_le_sum (s := univ) (fun p _ => largeBound (hc p))
  rw [← Finset.mul_sum,← Finset.mul_sum] at g
  linarith

end SlotCharge
