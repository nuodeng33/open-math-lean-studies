module

public import RankCompetition.NR01.TransferScaleLength
public import RankCompetition.NR01.TransferScaleSigns
public import RankCompetition.NR01.TransferScaleForced

/-! For each negative transformed entry there is a positive
contributor whose endpoints are disconnected after keeping
just its tight cells with positive transformed entry. This
holds at even and odd orders for every primitive power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale
open OddPower Diagonals

variable {n k r : ℕ} {i j : Fin n} {u v : Fin n → ℝ}

inductive Path (u v : Fin n → ℝ) (A : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | tight {i j : Fin n} (ha : A i j) (hp : 0 < slack n i j)
    (he : u i*v j = slack n i j) : Path u v A i j
  | join {i j a b : Fin n} (h : Path u v A i b) (g : Path u v A a b)
    (t : Path u v A a j) : Path u v A i j

lemma Path.positive (hn : 0 < n) {A : Fin n → Fin n → Prop}
    (hs : ∀ i j, A i j → 0 < slack n i j → 0 < scaled (k*theta n) (length i j))
    (h : Path u v A i j) : Positive n k (2*cos (theta n)*(u i*v j)) := by
  induction h with
  | tight ha hp he =>
    rw [he]
    exact ⟨_,hs _ _ ha hp,entry hn _ _ _⟩
  | join _ _ _ ih ig it => exact ih.join ig it

variable {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}

theorem disconnected (hn : 3 ≤ n) (hk : Nat.Coprime k n)
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j)
    {A : Fin n → Fin n → Prop}
    (hs : ∀ i j, A i j → 0 < slack n i j → 0 < scaled (k*theta n) (length i j))
    (ht : scaled (k*theta n) (length i j) < 0) :
    ∃ l, 0 < U i l*V l j ∧ ¬Path (fun x => U x l) (V l) A i j := by
  have hn' : 0 < n := by omega
  have hc := mul_pos (by norm_num : (0:ℝ) < 2) (Odd.Gon.cos_pos hn)
  obtain ⟨l,hl,hf⟩ := unforced hn' hk (fun l => 2*cos (theta n)*(U i l*V l j))
    (fun _ => mul_nonneg hc.le (mul_nonneg (hu _ _) (hv _ _))) (entry hn' _ i j)
    (by rw [he,mul_sum]) ht
  exact ⟨l,pos_of_mul_pos_right hl hc.le,fun h => hf (h.positive hn' hs)⟩

theorem shorter (hn : 3 ≤ n) (h : Hit n k (length i j))
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    ∃ l, 0 < U i l*V l j ∧
      ¬Path (fun x => U x l) (V l) (fun a b => length a b < length i j) i j :=
  disconnected hn h.primitive hu hv he
    (fun _ _ hs hp => h.positive (length_pos hn hp) hs) h.negative

end RankCompetition.NR01.Transfer.Scale
