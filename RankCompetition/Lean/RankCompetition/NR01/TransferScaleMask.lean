module

public import RankCompetition.NR01.TransferScaleLinks
public import RankCompetition.NR01.TransferScaleClosure

/-! A finite support obstruction obtained from primitive powers.
Keep singleton positions of a specified label whose transformed
target is positive, and take their alternating-path closure. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r k : ℕ} {P : Pattern n r} {i j : Fin n} {l : Fin r}

inductive Chain (P : Pattern n r) (l : Fin r) (k : ℕ) : Fin n → Fin n → Prop
  | single {i j : Fin n} (active : P i l j) (alone : ∀ m, m ≠ l → ¬P i m j)
    (plus : 0 < scaled (k*theta n) (length i j)) : Chain P l k i j
  | join {i j a b : Fin n} (x : Chain P l k i b) (y : Chain P l k a b)
    (z : Chain P l k a j) : Chain P l k i j

def Pass (P : Pattern n r) :=
  ∀ k, Nat.Coprime k n → ∀ i j, scaled (k*theta n) (length i j) < 0 →
    ∃ l, P i l j ∧ ¬Chain P l k i j

def mask (U : Fin n → Fin r → ℝ) (V : Fin r → Fin n → ℝ) : Pattern n r :=
  fun i l j => 0 < U i l*V l j

variable {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}

lemma Chain.path (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j)
    (h : Chain (mask U V) l k i j) :
    Path (fun i => U i l) (V l) (fun a b => 0 < scaled (k*theta n) (length a b)) i j := by
  induction h with
  | @single i j ha hm hp =>
    have hh : slack n i j = U i l*V l j := by
      rw [he]
      exact sum_eq_single_of_mem l (mem_univ _) fun m _ hne =>
        le_antisymm (le_of_not_gt (hm m hne)) (mul_nonneg (hu _ _) (hv _ _))
    exact .tight hp (by rw [hh];exact ha) hh.symm
  | join _ _ _ ih ig it => exact .join ih ig it

theorem pass (hn : 3 ≤ n) (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) : Pass (mask U V) := by
  intro k hk i j ht
  obtain ⟨l,hl,hf⟩ := disconnected hn hk hu hv he
    (A := fun a b => 0 < scaled (k*theta n) (length a b)) (fun _ _ h _ => h) ht
  exact ⟨l,hl,fun h => hf (h.path hu hv he)⟩

end RankCompetition.NR01.Transfer.Scale
