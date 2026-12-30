module

public import LogRank.DyadStart
public import LogRank.DyadMinimum

/-! At zero average entropy, every positive tuple belongs to one
specified product of cosets. Their joint mass is an ordinary product. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup G] {m : ℕ} {p : Fin m → Law G} {a : G}
    {S : Finset (Fin m → G)} {U : AddSubgroup G} {K L : ℝ}

def slice (p : Law G) (U : AddSubgroup G) (a : G) : ℝ :=
  ∑ x, if x-a ∈ U then p.val x else 0

theorem slice_nonneg (p : Law G) (U : AddSubgroup G) (a : G) :
    0 ≤ slice p U a := sum_nonneg fun x _ => ite_nonneg (nn p x) le_rfl

theorem slice_le_one (p : Law G) (U : AddSubgroup G) (a : G) :
    slice p U a ≤ 1 := by
  apply le_trans _ (total p).le
  exact sum_le_sum fun x _ => by split; exact le_rfl; exact nn p x

theorem slice_witness (p : Law G) (U : AddSubgroup G) :
    ∃ a, 0 < slice p U a := by
  obtain ⟨a,ha⟩ := witness p
  refine ⟨a,ha.trans_le ?_⟩
  simpa [slice] using (single_le_sum (f := fun x => if x-a ∈ U then p.val x else 0)
    (fun x _ => ite_nonneg (nn p x) le_rfl) (mem_univ a))

theorem cosets_of_zero (hs : 0 < weight (draws p) S)
    (hz : average (within (draws p) S) (trim selectSum U) = 0) :
    ∃ z : Fin m → G, weight (draws p) S ≤ ∏ i, slice (p i) U (z i) := by
  obtain ⟨z,hz'⟩ := witness (within (draws p) S)
  refine ⟨z,?_⟩
  unfold slice
  rw [Fintype.prod_sum]
  apply sum_le_sum
  intro x _
  have hn : 0 ≤ ∏ i, if x i-z i ∈ U then (p i).val (x i) else 0 :=
    prod_nonneg fun i _ => ite_nonneg (nn _ _) le_rfl
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    rcases (nn (draws p) x).eq_or_lt with he|hp
    · exact he.symm.trans_le hn
    have h (i : Fin m) : x i - z i ∈ U := by
      have hh := constant_on hz (fun j => if j = i then 1 else 0) (within_pos hs hx hp) hz'
      simp only [trim,singleton_sum,project_eq] at hh
      exact hh
    simp only [h,ite_true,draws,le_refl]
  rw [ite_eq_right hx]
  exact hn

theorem certificate (ht : Binary G) (hK : 0 ≤ K) (hl : K+3088 ≤ L)
    (hu : L ≤ 2*K) (hp : 0 < weight (draws p) (hit m a)) :
    ∃ (U : AddSubgroup G) (z : Fin m → G), 0 < ∏ i, slice (p i) U (z i) ∧
      K*size U - log (∏ i, slice (p i) U (z i)) ≤
        -(L+1)*log (weight (draws p) (hit m a)) := by
  obtain ⟨S,V,hs,hz,h⟩ := terminal ht (select_add ht m) hK hl hu hp
  obtain ⟨z,he⟩ := cosets_of_zero hs hz
  refine ⟨V,z,hs.trans_le he,?_⟩
  have hL : 0 ≤ L := by linarith only [hl,hK]
  linarith only [log_le_log hs he,h,mul_le_mul_of_nonneg_left (start hp) hL]

end LogRank.Dyad
