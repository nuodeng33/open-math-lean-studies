module

public import RA18.SparseIndexForm
public import RA18.SparseCliqueExchange
import Mathlib.Tactic.Linarith

/-! A failed complement of a tight triple has a strictly positive
two-plane. This excludes an indefinite singular complement without
assuming generic positions, nonvanishing minors or uniform weights. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι (Fin 3) ℝ} {w : ι → ℝ} {J T I : Finset ι}
    {i j k : ι}

namespace Index

private theorem retained (hJ : ¬ Wins A w J) (he : Effective A w T j)
    (hj : j ∈ J) (hk : k ∈ J) (ht : k ∈ T) (hne : k ≠ j) :
    ∃ i ∈ T, i ∉ J ∧ T ⊆ insert i J := by
  have hn : ¬ T ⊆ J := by
    intro h
    exact hJ fun x => (sub_nonneg.mp (he.psd x)).trans
      (sum_le_sum_of_subset_of_nonneg h fun a _ _ => sq_nonneg ((A *ᵥ x) a))
  obtain ⟨i,hi,hn⟩ := not_subset.mp hn
  have hij : i ≠ j := fun h => hn (h.symm ▸ hj)
  have hik : i ≠ k := fun h => hn (h.symm ▸ hk)
  have ht' : ({i,k,j} : Finset ι) ⊆ T := by simp [insert_subset_iff,hi,ht,he.mem]
  have hh := eq_of_subset_of_card_le ht' (by simp [he.card,hij,hik,hne])
  refine ⟨i,hi,hn,?_⟩
  rw [← hh]
  simp [insert_subset_iff,hj,hk]

/-- An effective exchange entering each outside label suffices.
Only the missing-label exchange needs to be effective in the proof. -/
theorem strict_hyperplane (hc : 3 ≤ J.card) (hJ : ¬ Wins A w J)
    (enter : ∀ j ∈ J, ∃ T, Effective A w T j ∧ ∃ k ∈ T, k ∈ J ∧ k ≠ j)
    (ht : Wins A w T) (hs : T ⊆ insert i J) (hT : T.card = 3) :
    ∀ x, x ≠ 0 → (A *ᵥ x) i = 0 → 0 < gap A w J x := by
  have hn : ¬ J ⊆ T := fun h =>
    hJ ((eq_of_subset_of_card_le h (hT.le.trans hc)).symm ▸ ht)
  obtain ⟨j,hj,hout⟩ := not_subset.mp hn
  obtain ⟨R,he,k,hk,hk',hne⟩ := enter j hj
  obtain ⟨l,_,_,hr⟩ := retained hJ he hj hk' hk hne
  exact fun _ => positive hJ ht hs hj hout he hr

theorem complement_plane_of_enters (hn : 6 ≤ Fintype.card ι) (hc : I.card = 3)
    (enter : ∀ j ∉ I, ∃ T, Effective A w T j ∧ ∃ k ∈ T, k ∉ I ∧ k ≠ j)
    (hj : ¬ Wins A w Iᶜ) :
    ∃ i ∈ I, ∀ x, x ≠ 0 → (A *ᵥ x) i = 0 → 0 < gap A w Iᶜ x := by
  have he (j : ι) (h : j ∈ Iᶜ) :
      ∃ T, Effective A w T j ∧ ∃ k ∈ T, k ∈ Iᶜ ∧ k ≠ j := by
    obtain ⟨T,ha,k,hk,hk',hne⟩ := enter j (mem_compl.mp h)
    exact ⟨T,ha,k,hk,mem_compl.mpr hk',hne⟩
  have hcard : 3 ≤ Iᶜ.card := by rw [card_compl,hc];omega
  obtain ⟨j,h⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 3) hcard)
  obtain ⟨T,ha,k,hk,hk',hne⟩ := he j h
  obtain ⟨i,_,hi,hs⟩ := retained hj ha h hk' hk hne
  exact ⟨i,not_not.mp (mt mem_compl.mpr hi),
    strict_hyperplane hcard hj he (fun x => sub_nonneg.mp (ha.psd x)) hs ha.card⟩


theorem complement_plane (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hn : 6 ≤ Fintype.card ι) (hc : I.card = 3) (hi : Wins A w I)
    (hj : ¬ Wins A w Iᶜ) :
    ∃ i ∈ I, ∀ x, x ≠ 0 → (A *ᵥ x) i = 0 → 0 < gap A w Iᶜ x :=
  complement_plane_of_enters hn hc (multiple_exchange hm ht hc
    (fun x => sub_nonneg.mpr (hi x))) hj

omit [DecidableEq ι] in
/-- The two vectors are orthogonal, nonzero, and every nonzero linear
combination gives a strict gain. -/
theorem strict_plane_vectors
    (hp : ∀ x, x ≠ 0 → (A *ᵥ x) i = 0 → 0 < gap A w J x) :
    ∃ x y : Fin 3 → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ x ⬝ᵥ y = 0 ∧
      ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → 0 < gap A w J (a • x + b • y) := by
  obtain ⟨x,hx,h⟩ := small_cut A (S := {i}) (by simp)
  have hx' := h i (mem_singleton_self i)
  let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun j => if j = 0 then A i else x
  obtain ⟨y,hy,h'⟩ := small_cut B (S := univ) (by simp)
  have hy' : (A *ᵥ y) i = 0 := by
    simpa [B,mulVec] using h' 0 (mem_univ _)
  have he : x ⬝ᵥ y = 0 := by
    simpa [B,mulVec] using h' 1 (mem_univ _)
  refine ⟨x,y,hx,hy,he,fun a b hab => hp _ ?_ ?_⟩
  · intro hz
    have ha := congrArg (fun z => x ⬝ᵥ z) hz
    have hb := congrArg (fun z => y ⬝ᵥ z) hz
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,he,
      dotProduct_comm y x,mul_zero,zero_add,add_zero,dotProduct_zero] at ha hb
    rcases hab with hn|hn
    · exact hx (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hn))
    exact hy (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hn))
  rw [mulVec_add,mulVec_smul,mulVec_smul,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,hx',hy',smul_zero,smul_zero,zero_add]

end Index
end RA18.Weight
