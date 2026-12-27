module
public import Fourteen
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace NonrationalPaper
open Fourteen NonrationalFourPolytopes StructureCompetition

theorem rigidity13 {p : Fin 13 → Vec} {L : Fin 21 → Form} (h : Thirteen.Pattern p L) :
    0 < Thirteen.ratio p L ∧ Thirteen.ratio p L ^ 2 + Thirteen.ratio p L = 1 :=
  h.anchors.rigidity h.seven

theorem descent14 {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Fourteen.Pattern p L)
    (K : Subfield ℝ) (hp : ∀ i k, p i k ∈ K) : Real.sqrt 5 ∈ K := by
  have hx : Fourteen.ratio p L ∈ K := Fourteen.ratio_mem K p L h hp
  rw [← Fourteen.forced_value h, two_mul]
  exact K.add_mem (K.add_mem hx hx) K.one_mem

private theorem rank_repair13 :
    Matrix.rank ((fun f i ↦ (Thirteen.Repair.dot f i : ℝ)) : Matrix (Fin 21) (Fin 13) ℝ) = 5 := by
  let M : Matrix (Fin 21) (Fin 13) ℝ := fun f i ↦ Thirteen.Repair.dot f i
  have hu : M.rank ≤ 5 :=
    Support.rank_le Thirteen.Repair.p Thirteen.Repair.L (fun f i ↦ Thirteen.Repair.eval f i)
  let Ai : Matrix (Fin 5) (Fin 5) ℤ := fun i j ↦ Thirteen.Repair.dot (![0,1,2,3,8] i) (![0,2,3,4,10] j)
  let A : Matrix (Fin 5) (Fin 5) ℝ := M.submatrix ![0,1,2,3,8] ![0,2,3,4,10]
  let Bi : Matrix (Fin 5) (Fin 5) ℤ := !![0,2,0,-1,0;-1,-1,1,1,0;0,-1,0,1,0;1,-1,0,-1,0;-1,3,-1,1,1]
  have hABi : Ai * Bi = 1 := by decide
  have hAB := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℤ ↦ (Int.castRingHom ℝ).mapMatrix X) hABi
  rw [map_mul,map_one] at hAB
  change A * (Int.castRingHom ℝ).mapMatrix Bi = 1 at hAB
  have hd : A.det ≠ 0 := by
    intro h
    have hh := congrArg Matrix.det hAB
    rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at hh
    exact zero_ne_one hh
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at hr
  exact le_antisymm hu (hr ▸ Matrix.rank_submatrix_le M ![0,1,2,3,8] ![0,2,3,4,10])

private theorem rank_repair14 :
    Matrix.rank ((fun f i ↦ (Fourteen.Repair.dot f i : ℝ)) : Matrix (Fin 20) (Fin 14) ℝ) = 5 := by
  let M : Matrix (Fin 20) (Fin 14) ℝ := fun f i ↦ Fourteen.Repair.dot f i
  have hu : M.rank ≤ 5 :=
    Support.rank_le Fourteen.Repair.p Fourteen.Repair.L (fun f i ↦ Fourteen.Repair.eval f i)
  let Ai : Matrix (Fin 5) (Fin 5) ℤ := fun i j ↦ Fourteen.Repair.dot (![0,1,9,12,15] i) (![0,1,2,11,12] j)
  let A : Matrix (Fin 5) (Fin 5) ℝ := M.submatrix ![0,1,9,12,15] ![0,1,2,11,12]
  let Bi : Matrix (Fin 5) (Fin 5) ℤ := !![1,0,-1,1,0;-1,0,1,-1,1;-2,0,2,-1,0;3,1,-4,2,0;13,0,-12,6,0]
  have hABi : Ai * Bi = 1 := by decide
  have hAB := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℤ ↦ (Int.castRingHom ℝ).mapMatrix X) hABi
  rw [map_mul,map_one] at hAB
  change A * (Int.castRingHom ℝ).mapMatrix Bi = 1 at hAB
  have hd : A.det ≠ 0 := by
    intro h
    have hh := congrArg Matrix.det hAB
    rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at hh
    exact zero_ne_one hh
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at hr
  exact le_antisymm hu (hr ▸ Matrix.rank_submatrix_le M ![0,1,9,12,15] ![0,1,2,11,12])

/-- The additional rank-five integer product claim in the published Theorem 4.1. -/
theorem integer_repair13 :
    ∃ (p : Fin 13 → Fin 5 → ℤ) (L : Fin 21 → Fin 5 → ℤ),
      let M : Matrix (Fin 21) (Fin 13) ℝ := fun f i ↦ (Integral.product (L f) (p i) : ℝ)
      M.rank = 5 ∧ M 3 12 = 1 ∧ Thirteen.onFace 3 12 = true ∧
      ∀ f i, ¬ (f = 3 ∧ i = 12) →
        if Thirteen.onFace f i then M f i = 0 else 0 < M f i := by
  refine ⟨Thirteen.Repair.columns,Thirteen.Repair.tests,rank_repair13,?_,by decide,?_⟩
  · exact (Thirteen.Repair.eval 3 12).symm.trans Thirteen.Repair.extra
  · intro f i h
    have hcost : Thirteen.Repair.cost f i = 0 := ite_eq_right h
    have hr := Thirteen.Repair.repaired f i
    rw [hcost,Int.cast_zero,sub_zero,Thirteen.Repair.eval] at hr
    exact hr

theorem integer_repair14 :
    ∃ (p : Fin 14 → Fin 5 → ℤ) (L : Fin 20 → Fin 5 → ℤ),
      let M : Matrix (Fin 20) (Fin 14) ℝ := fun f i ↦ (Integral.product (L f) (p i) : ℝ)
      M.rank = 5 ∧ M 16 13 = 2 ∧ Fourteen.onFace 16 13 = true ∧
      ∀ f i, ¬ (f = 16 ∧ i = 13) →
        if Fourteen.onFace f i then M f i = 0 else 0 < M f i := by
  refine ⟨Fourteen.Repair.columns,Fourteen.Repair.tests,rank_repair14,?_,by decide,?_⟩
  · exact (Fourteen.Repair.eval 16 13).symm.trans Fourteen.Repair.extra
  · intro f i h
    have hcost : Fourteen.Repair.cost f i = 0 := ite_eq_right h
    have hr := Fourteen.Repair.repaired f i
    rw [hcost,Int.cast_zero,sub_zero,Fourteen.Repair.eval] at hr
    exact hr

open Fourteen.Menu
theorem menu_all_budgets13 (K : Subfield ℝ) :
    W_inf (strategy 13 K) targets13 = 0 ∧ ∀ j, 2 ≤ j → W (strategy 13 K) targets13 j = 0 :=
  labels13.larger_budgets K

theorem menu_all_budgets14 (K : Subfield ℝ) :
    W_inf (strategy 14 K) targets14 = 0 ∧ ∀ j, 2 ≤ j → W (strategy 14 K) targets14 j = 0 :=
  labels14.larger_budgets K

theorem menu_same_vertices13 (K : Subfield ℝ) :
    ∃ (a b : Config 13 K) (σ : Equiv.Perm (Fin 13)), a.val ≠ b.val ∧ b.val = a.val ∘ σ ∧
      Transfer.vertices b.val = Transfer.vertices a.val ∧ IsVertexSet (Transfer.vertices a.val) ∧
      (Transfer.vertices a.val).card = 13 ∧ targets13 ⊆ strategy 13 K a ∪ strategy 13 K b := by
  obtain ⟨a,b,h⟩ := labels13.witnesses K
  exact ⟨a,b,labels13.σ,h⟩

theorem menu_same_vertices14 (K : Subfield ℝ) :
    ∃ (a b : Config 14 K) (σ : Equiv.Perm (Fin 14)), a.val ≠ b.val ∧ b.val = a.val ∘ σ ∧
      Transfer.vertices b.val = Transfer.vertices a.val ∧ IsVertexSet (Transfer.vertices a.val) ∧
      (Transfer.vertices a.val).card = 14 ∧ targets14 ⊆ strategy 14 K a ∪ strategy 14 K b := by
  obtain ⟨a,b,h⟩ := labels14.witnesses K
  exact ⟨a,b,labels14.σ,h⟩

end NonrationalPaper
