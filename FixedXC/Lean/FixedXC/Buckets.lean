module

public import FixedXC.BucketRows
public import FixedXC.Parameters

/-!
Any prescribed fixed number of mutually separated clusters can have
linear size in the input. A single unused central slot between clusters
allows comparison of arbitrary representatives without requiring their
substitutions to preserve the Ramsey colour simultaneously.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedXC.Power

open Function
variable {m n r s d k : ℕ} {Q : ℝ}

private def space (m d : ℕ) (i : Fin m) : Fin (m*(d+2)) :=
  ⟨i.val*(d+2), Nat.mul_lt_mul_of_pos_right i.isLt (by omega)⟩

private theorem gap {i j : Fin m} (hij : i < j) (d : ℕ) :
    (space m d i).val + (d+2) ≤ (space m d j).val := by
  change i.val * (d+2) + (d+2) ≤ j.val * (d+2)
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hij

private theorem space_inj (m d : ℕ) : Injective (space m d) := by
  have h : StrictMono (space m d) := fun _ _ hij ↦ Fin.mk_lt_mk.mpr
    (Nat.mul_lt_mul_of_pos_right hij (by omega))
  exact h.injective

/-- Separated single-slot replacements compare through an unchanged row. -/
private theorem via_middle {A : Fin n → Fin k → Row s} {B : Fin n → Row s}
    (h : ∀ i l, Rapid 2 (update B i (A i l))) (hd : Q ≤ (d : ℝ))
    {i j : Fin n} (hij : i.val + (d+2) ≤ j.val) (x y : Fin k)
    {a b : Fin s} (hab : a < b) :
    Q * (A i x b * A j y a) ≤ A i x a * A j y b := by
  let t : Fin n := ⟨i.val + 1, by omega⟩
  have hit : t ≠ i := (show i < t from Nat.lt_succ_self _).ne'
  have htj : t ≠ j := (show t < j by change i.val+1 < j.val; omega).ne
  have htj' : t.val + d ≤ j.val := by change i.val + 1 + d ≤ j.val; omega
  have hi := (h i x).distant hab 1 i t le_rfl
  have hj := (h j y).distant hab d t j htj'
  rw [update_self, update_of_ne hit] at hi
  rw [update_of_ne htj, update_self] at hj
  have pos (u l e) : 0 < A u l e := by
    simpa only [update_self] using (h u l).1 u e
  have hlo := div_pos (pos i x b) (pos i x a)
  have hs : Q * (A i x b / A i x a) ≤ A j y b / A j y a := by
    calc
      _ ≤ (d+1 : ℝ) * (A i x b / A i x a) :=
        mul_le_mul_of_nonneg_right (by linarith) hlo.le
      _ ≤ (d+1 : ℝ) * (B t b / B t a) :=
        mul_le_mul_of_nonneg_left (by push_cast at hi; linarith) (by positivity)
      _ ≤ _ := hj
  rw [← mul_div_assoc, div_le_div_iff₀ (pos i x a) (pos j y a)] at hs
  linarith only [hs]

/-- The input multiplier depends on the number of clusters, not their size. -/
def bucketFactor (r m d : ℕ) : ℕ :=
  let l := m*(d+2)
  let N := pooledBound r l + 1
  N * (N * Fintype.card (Chart r l N) + 1)

theorem bucketFactor_pos (r m d : ℕ) : 0 < bucketFactor r m d :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

/-- The effective form of the cluster selection lemma. -/
theorem bucket_rows_at (r m : ℕ) {d : ℕ} (hd : Q ≤ (d : ℝ))
    (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : bucketFactor r m d * k ≤ n)
    (P : Fin n → Row r) :
    ∃ (s : ℕ) (_ : s ≤ r) (e : Grid m k ↪ Fin n) (A : Fin m → Fin k → Row s),
      (∀ z : Fin m → Fin k, Rapid Q (fun i ↦ A i (z i))) ∧
      ∀ w : Row r, ∃ c : Row s, ∀ i l, eval (P (e (i,l))) w = eval (A i l) c := by
  let l := m*(d+2)
  let N := pooledBound r l + 1
  let M := (N * Fintype.card (Chart r l N) + 1) * k
  have hM : N * Fintype.card (Chart r l N) * k < M := by
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hk
  have hN : N * M ≤ n := by unfold M; rw [← Nat.mul_assoc]; exact hn
  obtain ⟨s,hs,e,A,B,hu,ht⟩ := raw_rows (show pooledBound r l ≤ N from Nat.le_succ _) hM hN P
  let g : Grid m k ↪ Grid l k :=
    ⟨fun x ↦ (space m d x.1,x.2), fun _ _ h ↦ Prod.ext
      (space_inj m d (congrArg Prod.fst h)) (congrArg (fun z : Grid l k ↦ z.2) h)⟩
  refine ⟨s,hs,g.trans e,A ∘ space m d,fun z ↦ ?_,fun w ↦ ?_⟩
  · constructor
    · intro i a
      exact (show 0 < A (space m d i) (z i) a from by
        simpa only [update_self] using (hu (space m d i) (z i)).1 (space m d i) a)
    · exact fun i j hij a b hab ↦ via_middle hu hd (gap hij d) (z i) (z j) hab
  · obtain ⟨c,hc⟩ := ht w
    exact ⟨c,fun i j ↦ hc (space m d i) j⟩

/-- Any sufficiently long list of rows contains m disjoint clusters, each of
a fixed positive fraction of the input size, on which all signed linear tests
survive in a single reduced coordinate system. Every transversal is rapid. -/
theorem bucket_rows (r m : ℕ) (Q : ℝ) :
    ∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, 0 < k → ∀ n : ℕ, D*k ≤ n → ∀ P : Fin n → Row r,
    ∃ (s : ℕ) (_ : s ≤ r) (e : Grid m k ↪ Fin n) (A : Fin m → Fin k → Row s),
      (∀ z : Fin m → Fin k, Rapid Q (fun i ↦ A i (z i))) ∧
      ∀ w : Row r, ∃ c : Row s, ∀ i l, eval (P (e (i,l))) w = eval (A i l) c := by
  obtain ⟨d,hd⟩ := exists_nat_gt Q
  exact ⟨bucketFactor r m d, bucketFactor_pos _ _ _, bucket_rows_at r m hd.le⟩

end FixedXC.Power
