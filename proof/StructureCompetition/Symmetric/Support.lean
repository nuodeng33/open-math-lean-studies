module

public import StructureCompetition.Symmetric.BoundaryErrors
public import StructureCompetition.StableCore.CoreEquivalence

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}


/-! SYMMETRIC §1, largest open restriction. The support retains precisely
the indices of the nonzero slots. Its cardinality counts no padded zeros. -/

open scoped Classical

noncomputable def supportCount (A : Fin m → RankOneAtom 𝕜 n) : ℕ :=
  (Finset.univ.filter fun i => A i ≠ 0).card

def exactSupport (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) : Set (Fin m → RankOneAtom 𝕜 n) :=
  {A | (effMap 𝕜 n m A).1.rank = supportCount A}

lemma supportCount_sum (A : Fin m → RankOneAtom 𝕜 n) :
    supportCount A = ∑ i, if A i ≠ 0 then 1 else 0 := by
  simp only [supportCount, Finset.sum_boole, Nat.cast_id]

lemma supportCount_succ (A : Fin (m+1) → RankOneAtom 𝕜 n) :
    supportCount A = (if A 0 ≠ 0 then 1 else 0) + supportCount (Fin.tail A) := by
  rw [supportCount_sum, Fin.sum_univ_succ, supportCount_sum]; rfl

lemma supportCount_permute (e : Equiv.Perm (Fin m)) (A : Fin m → RankOneAtom 𝕜 n) :
    supportCount (A ∘ e) = supportCount A := by
  rw [supportCount_sum, supportCount_sum]
  exact Equiv.sum_comp e (fun i => if A i ≠ 0 then (1 : ℕ) else 0)

lemma effMap_permute (e : Equiv.Perm (Fin m)) (A : Fin m → RankOneAtom 𝕜 n) :
    effMap 𝕜 n m (A ∘ e) = effMap 𝕜 n m A := Equiv.sum_comp e (fun i => (A i).1)

lemma exactSupport_permute (e : Equiv.Perm (Fin m)) (A : Fin m → RankOneAtom 𝕜 n) :
    A ∘ e ∈ exactSupport 𝕜 n m ↔ A ∈ exactSupport 𝕜 n m := by
  simp only [exactSupport, Set.mem_ofPred_eq, effMap_permute, supportCount_permute]

lemma supportCount_eq_card (A : Fin m → RankOneAtom 𝕜 n) :
    supportCount A = Fintype.card {i // A i ≠ 0} :=
  (Fintype.card_subtype _).symm

noncomputable def activeOrder (A : Fin m → RankOneAtom 𝕜 n) :
    Fin (supportCount A) ≃ {i // A i ≠ 0} :=
  (Fintype.equivFinOfCardEq (supportCount_eq_card A).symm).symm

noncomputable def compactTuple (A : Fin m → RankOneAtom 𝕜 n) :
    Fin (supportCount A) → RankOneAtom 𝕜 n := fun j => A (activeOrder A j).val

lemma compactTuple_sum (A : Fin m → RankOneAtom 𝕜 n) :
    effMap 𝕜 n (supportCount A) (compactTuple A) = effMap 𝕜 n m A := by
  calc
    _ = ∑ i : {i // A i ≠ 0}, (A i.val).val :=
      (activeOrder A).sum_comp (fun i => (A i.val).val)
    _ = ∑ i ∈ Finset.univ.filter (fun i => A i ≠ 0), (A i).val := by
      exact (Finset.sum_subtype _ (fun i => by simp) (fun i => (A i).val)).symm
    _ = _ := Finset.sum_filter_of_ne fun i _ h he => h (by rw [he, coe_zero])

lemma rank_le_support (A : Fin m → RankOneAtom 𝕜 n) :
    (effMap 𝕜 n m A).1.rank ≤ supportCount A := by
  rw [← compactTuple_sum A]
  exact effMap_rank_le _

/-- The rank test in §1 is exactly independence on the active subfamily. -/
theorem support_rank_iff_independent (A : Fin m → RankOneAtom 𝕜 n) :
    A ∈ exactSupport 𝕜 n m ↔
      LinearIndepOn 𝕜 (fun i => atomDir (A i)) {i | A i ≠ 0} := by
  let B := compactTuple A
  let P : Raw 𝕜 n (supportCount A) := fun j => (atomSignReal (B j), atomDir (B j))
  have he : rawMap P = effMap 𝕜 n m A := by
    rw [rawMap, show collapse P = B from funext fun j => mkAtom_dir (B j)]
    exact compactTuple_sum A
  have hw : ∀ j, (P j).1 ≠ 0 := by
    intro j; dsimp only [P, atomSignReal]; split <;> norm_num
  change (effMap 𝕜 n m A).1.rank = supportCount A ↔ _
  rw [← he, raw_full_rank_iff, and_iff_left hw]
  exact linearIndependent_equiv (activeOrder A) (f := fun i => atomDir (A i.val))

theorem openLocus_subset_exactSupport (hm : m ≤ n) :
    openLocus (effMap 𝕜 n m) ⊆ exactSupport 𝕜 n m :=
  fun _ h => open_rank_support hm h

theorem exactSupport_zero :
    (fun _ => 0) ∈ exactSupport 𝕜 n m := by
  simp [exactSupport, effMap, supportCount, Matrix.rank_zero]

lemma tail_exactSupport {A : Fin (m+1) → RankOneAtom 𝕜 n}
    (hs : A ∈ exactSupport 𝕜 n (m+1)) (h : A 0 ≠ 0) :
    Fin.tail A ∈ exactSupport 𝕜 n m ∧
    (effMap 𝕜 n m (Fin.tail A)).1.rank < (effMap 𝕜 n (m+1) A).1.rank := by
  change (effMap 𝕜 n (m+1) A).1.rank = supportCount A at hs
  rw [supportCount_succ, ite_eq_left h] at hs
  have hadd := rank_add_le_herm (A 0).1 (effMap 𝕜 n m (Fin.tail A))
  rw [← effMap_succ] at hadd
  have hr := (A 0).2
  have hle := rank_le_support (Fin.tail A)
  change (effMap 𝕜 n m (Fin.tail A)).1.rank = supportCount (Fin.tail A) ∧ _
  omega

end StructureCompetition.RankOneAtom
