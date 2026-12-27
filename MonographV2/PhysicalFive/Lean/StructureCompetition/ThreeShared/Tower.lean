module

public import StructureCompetition.ThreeShared.Flag

/-! The nested spaces indexed by the number of additional vectors beyond the first six gates. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

/-- The source's P_{7+i}. -/
def extra (i : ℕ) : ℝ[X] := G*T*H^i

def tower : ℕ → Reg
  | 0 => W
  | k+1 => augment (tower k) (extra k)

/-- Only the restriction m ≥ 6 is used. -/
def targets (m : ℕ) : Reg := tower (m-6)

theorem extra_monic (i : ℕ) : (extra i).Monic :=
  (G_monic.mul (monic_T P)).mul ((monic_H P).pow i)

theorem extra_degree (i : ℕ) : (extra i).natDegree = 32 + 8*i := by
  rw [extra,(G_monic.mul (monic_T P)).natDegree_mul ((monic_H P).pow i),
    G_monic.natDegree_mul (monic_T P),natDegree_pow,G_degree,degree_T,degree_H]
  omega

theorem extra_succ (i : ℕ) : extra (i+1) = extra i * H := by
  simp only [extra,pow_succ,mul_assoc]

theorem tower_bound (k : ℕ) : bounded (tower k) (24+8*k) := by
  induction k with
  | zero => exact W_bound
  | succ k ih =>
    apply bounded_augment (bounded_mono ih (by omega))
    rw [extra_degree]
    omega

theorem tower_finite (k : ℕ) : FiniteDimensional ℝ (tower k) := by
  induction k with
  | zero => rw [tower]; infer_instance
  | succ k ih =>
    rw [tower]
    exact finiteDimensional_sup _ _

theorem tower_rank (k : ℕ) : finrank ℝ (tower k) = 8+k := by
  induction k with
  | zero => exact W_rank
  | succ k ih =>
    let := tower_finite k
    have hn : extra k ∉ tower k := above_bound (tower_bound k) (by rw [extra_degree]; omega)
    rw [tower,rank_augment hn,ih,Nat.add_assoc]

theorem tower_mono : Monotone tower :=
  monotone_nat_of_le_succ (fun k => by rw [tower]; exact le_sup_left)

theorem base_le (k : ℕ) : W ≤ tower k := tower_mono (Nat.zero_le k)

theorem dim_targets {m : ℕ} (hm : 6 ≤ m) : finrank ℝ (targets m) = m+2 := by
  rw [targets,tower_rank]
  omega

theorem targets_mono : Monotone targets := fun _ _ h => tower_mono (Nat.sub_le_sub_right h _)

lemma mem_A : A ∈ W := new_mem _ _
lemma mem_G : G ∈ W := old_mem (new_mem _ _)
lemma V_le : V ≤ W := V_le_plane _ _ _

theorem mem_base_iff (p : ℝ[X]) :
    p ∈ W ↔ ∃ v ∈ V, ∃ a b : ℝ, p = v + b • G + a • A := by
  constructor
  · intro hp
    obtain ⟨q,hq,a,rfl⟩ := mem_augment.mp hp
    obtain ⟨v,hv,b,rfl⟩ := mem_augment.mp hq
    exact ⟨v,hv,a,b,rfl⟩
  · rintro ⟨v,hv,a,b,rfl⟩
    exact W.add_mem (W.add_mem (V_le hv) (W.smul_mem b mem_G)) (W.smul_mem a mem_A)

/-- Truncating at an earlier level discards exactly the subsequent pivots. -/
theorem truncate {i k : ℕ} {p : ℝ[X]} (hp : p ∈ tower k)
    (hd : p.natDegree < 32+8*i) : p ∈ tower i := by
  induction k with
  | zero => exact base_le _ hp
  | succ k ih =>
    by_cases hi : k+1 ≤ i
    · exact tower_mono hi hp
    obtain ⟨q,hq,a,rfl⟩ := mem_augment.mp hp
    by_cases ha : a = 0
    · apply ih
      simpa [ha] using hq
    have hq' := tower_bound k _ hq
    have eq : (a • extra k).natDegree = 32+8*k := by
      rw [natDegree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero ha),extra_degree]
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega : q.natDegree < (a • extra k).natDegree)] at hd
    omega

end

end StructureCompetition.ThreeShared
