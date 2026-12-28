module

public import StructureCompetition.PencilSelection.ThirdRelation
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# A ten-point test for coprimality after removing a prescribed root

ONE-DIRECTION-SHARED.md §3. Two polynomials of degrees at most seven
and five vanish at zero. Their ten selected multiples span X if their
evaluation matrix is invertible. This is an open condition on a moving
pair of readouts.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev TenMatrix := Matrix (Fin 10) (Fin 10) ℝ

def sampleNumber (i : ℕ) : ℤ := i - (if i < 5 then 5 else 4 : ℤ)

def sampleAt (i : ℕ) : ℝ := jetScalar (sampleNumber i*2^222)

def sampleTerm (p q : ℝ[X]) (j : Fin 10) :=
  if j.val < 4 then p*X^j.val else q*X^(j.val-4)

def sampleMatrix (p q : ℝ[X]) : TenMatrix :=
  Matrix.of fun i j => (sampleTerm p q j).eval (sampleAt i.val)

theorem sampleAt_eq (i : ℕ) : sampleAt i = (sampleNumber i : ℝ)/4 := by
  simp only [sampleAt,jetScalar,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  norm_num [jetUnit]
  ring

theorem sampleAt_injective : Function.Injective sampleAt := by
  intro i j he
  rw [sampleAt_eq,sampleAt_eq,div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0),Int.cast_inj] at he
  unfold sampleNumber at he
  split at he <;> split at he <;> omega

theorem sampleAt_ne (i : ℕ) : sampleAt i ≠ 0 := by
  rw [sampleAt_eq]
  apply div_ne_zero _ (by norm_num)
  apply Int.cast_ne_zero.mpr
  unfold sampleNumber
  split <;> omega

def testNodes := insert 0 (Finset.univ.image (fun i : Fin 10 => sampleAt i.val))

theorem testNodes_card : testNodes.card = 11 := by
  have hn : 0 ∉ (Finset.univ.image (fun i : Fin 10 => sampleAt i.val)) := by
    intro h
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
    exact sampleAt_ne i.val he
  have hi : Function.Injective (fun i : Fin 10 => sampleAt i.val) :=
    fun _ _ he => Fin.ext (sampleAt_injective he)
  rw [testNodes,Finset.card_insert_of_notMem hn,Finset.card_image_of_injective _ hi,
    Finset.card_univ,Fintype.card_fin]

variable {p q : ℝ[X]} {x : ℝ}

theorem testNodes_unique (hp : p.natDegree ≤ 10) (h₀ : p.eval 0 = 0)
    (hn : ∀ i : Fin 10, p.eval (sampleAt i.val) = 0) : p = 0 := by
  by_contra he
  have hh : testNodes.val ⊆ p.roots := by
    intro u hu
    apply (Polynomial.mem_roots he).mpr
    rcases Finset.mem_insert.mp (show u ∈ testNodes from hu) with rfl|hu
    · exact h₀
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact hn i
  have hc := card_le_degree_of_subset_roots hh
  rw [testNodes_card] at hc
  omega

theorem sample_degree (hp : p.natDegree ≤ 7) (hq : q.natDegree ≤ 5) (j : Fin 10) :
    (sampleTerm p q j).natDegree ≤ 10 := by
  unfold sampleTerm
  split <;> apply natDegree_mul_le.trans <;> rw [natDegree_X_pow] <;> omega

theorem sample_zero (hp : p.eval x = 0) (hq : q.eval x = 0) (j : Fin 10) :
    (sampleTerm p q j).eval x = 0 := by
  unfold sampleTerm
  split <;> simp only [eval_mul,hp,hq,zero_mul]

end
end StructureCompetition.PencilSelection
