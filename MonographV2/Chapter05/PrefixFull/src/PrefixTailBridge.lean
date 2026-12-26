import PrefixTailSemi

open Polynomial Set
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open MF25.DoubleOrbit.Chart (pack pack_bound pack_coords coords_pack)
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 1600000
namespace MF25.PrefixFreedom
open Projection
noncomputable section
variable {A : Set CutMat} {V : Space ℝ} {b k m j r : ℕ} {p : ℝ[X]}

lemma FamilyHistory.enlarge (H : FamilyHistory A b k V) {d : ℕ} (bd : b≤d) :
    FamilyHistory A d k V := by
  induction H with
  | start => exact .start
  | step _ hf hg cap test ih => exact .step ih hf hg (cap.trans bd) test

lemma FamilyHistory.suffix_run (H : FamilyHistory A b k V) (h : suffix A k V p j) :
    suffix A 0 (inputs ℝ) p (k+j) := by
  induction H generalizing j with
  | start => simpa using h
  | @step k V f g _ hf hg _ cut ih =>
    rw [show k+1+j=k+(j+1) by omega]
    apply ih
    rw [suffix]
    exact .inr ⟨cut,f,hf,g,hg,h⟩

lemma FamilyHistory.complete (H : FamilyHistory A b k V) (h : suffix A k V p j) :
    ∃ n≤k+j, ∃ B : ℕ, ∃ W : Space ℝ, FamilyHistory A B n W ∧ p∈W := by
  induction j generalizing k b V with
  | zero =>
    rw [suffix] at h
    exact ⟨k,le_rfl,b,V,H,h⟩
  | succ j ih =>
    rw [suffix] at h
    rcases h with hp | ⟨cut,f,hf,g,hg,rest⟩
    · exact ⟨k,by omega,b,V,H,hp⟩
    rw [show k+(j+1)=k+1+j by omega]
    exact ih (.step (H.enlarge (le_max_left b (f*g).natDegree)) hf hg (le_max_right ..) cut) rest

lemma suffix_exact (hr : 0<r) (y : Rows (r+1)) :
    y∈familyOutputs A m r ↔
      suffix A 0 (inputs ℝ) (pack y) m ∧ y (Fin.last r) ≠ 0 := by
  constructor
  · rintro ⟨n,hn,b,W,p,H,hp,hd,rfl⟩
    have stop : suffix A n W p (m-n) := by
      cases m-n with
      | zero => rwa [suffix]
      | succ j => rw [suffix]; exact .inl hp
    have h := H.suffix_run stop
    rw [Nat.add_sub_of_le hn] at h
    refine ⟨?_,?_⟩
    · rwa [show pack (fun i : Fin (r+1) => p.coeff i.val)=p from pack_coords p hd.le]
    · change p.coeff r ≠ 0
      rw [← hd]
      exact leadingCoeff_ne_zero.mpr (by
        intro hp0
        rw [hp0,natDegree_zero] at hd
        omega)
  · rintro ⟨run,hne⟩
    have initial : FamilyHistory A 1 0 (inputs ℝ) := .start
    obtain ⟨n,hn,B,W,H,hp⟩ := initial.complete run
    have eq : (pack y).coeff r = y (Fin.last r) := congrFun (coords_pack y) (Fin.last r)
    exact ⟨n,by omega,B,W,pack y,H,hp,natDegree_eq_of_le_of_coeff_ne_zero (pack_bound y)
      (by rwa [eq]),(coords_pack y).symm⟩

/-- The set consists only of outputs of actual programs. Arbitrary cut
matrices are allowed in A, and unachievable choices contribute no points. -/
theorem family_outputs_semi (hA : Semi (fun P => P∈A)) (m : ℕ) (hr : 0<r) :
    Semi (fun y => y∈familyOutputs A m r) := by
  let g : Fin 2 → ℝ[X] := ![1,X]
  have eq : space g = inputs ℝ := by
    have he : range g = {(1:ℝ[X]),X} := by
      ext q
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp [g]
      · rintro (rfl | h)
        · exact ⟨0,rfl⟩
        exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
    rw [space,he,inputs]
  have bound : ∀ x : Rows (r+1), ∀ i, (g i).natDegree≤2^0 := by
    intro _ i
    fin_cases i <;> simp [g]
  have test := semi_suffix (g:=fun _ : Rows (r+1) => g) (r:=r) hA
    (fun i => MultiplicationBudget.DropUnion.isPolyRows_const _) bound PMap.id m
  rw [eq] at test
  exact (test.and ((PMap.proj (Fin.last r)).scalar.zero.neg)).congr
    fun y => (suffix_exact hr y).symm

theorem family_empty_closure_interior (hA : Semi (fun P => P∈A)) (hr : 0<r)
    (ho : interior (familyOutputs A m r)=∅) :
    interior (closure (familyOutputs A m r)) = ∅ := by
  by_contra he
  have hi := interior_of_closure (family_outputs_semi hA m hr) (Set.ne_empty_iff_nonempty.mp he)
  exact hi.ne_empty ho

#print axioms family_outputs_semi
#print axioms family_empty_closure_interior
end
end MF25.PrefixFreedom
