module
public import ShellLaw
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
open scoped BigOperators
variable {s : ℕ}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
private theorem fourth_kernel (p : ℕ → ℝ) (i j k l : Fin s) :
    p (({i} ∪ {j}) ∪ ({k} ∪ {l}) : Finset (Fin s)).card =
        p 4*1 +
        (p 3-p 4)*(if j=i then 1 else 0) +
        (p 3-p 4)*(if k=i then 1 else 0) +
        (p 3-p 4)*(if l=i then 1 else 0) +
        (p 3-p 4)*(if k=j then 1 else 0) +
        (p 3-p 4)*(if l=j then 1 else 0) +
        (p 3-p 4)*(if l=k then 1 else 0) +
        (p 2-3*p 3+2*p 4)*(if k=i then (if j=i then 1 else 0) else 0) +
        (p 2-3*p 3+2*p 4)*(if l=i then (if j=i then 1 else 0) else 0) +
        (p 2-3*p 3+2*p 4)*(if l=i then (if k=i then 1 else 0) else 0) +
        (p 2-3*p 3+2*p 4)*(if l=j then (if k=j then 1 else 0) else 0) +
        (p 2-2*p 3+p 4)*(if l=k then (if j=i then 1 else 0) else 0) +
        (p 2-2*p 3+p 4)*(if l=j then (if k=i then 1 else 0) else 0) +
        (p 2-2*p 3+p 4)*(if k=j then (if l=i then 1 else 0) else 0) +
        (p 1-7*p 2+12*p 3-6*p 4)*(if l=i then (if k=i then (if j=i then 1 else 0) else 0) else 0) := by
  classical
  by_cases hij : i=j <;> by_cases hik : i=k <;> by_cases hil : i=l <;>
    by_cases hjk : j=k <;> by_cases hjl : j=l <;> by_cases hkl : k=l <;>
    simp_all [eq_comm] <;> ring

private def w4 (a : Fin s → ℝ) (f : Fin s → Fin s → Fin s → Fin s → ℝ) :=
  ∑i, a i * ∑j, a j * ∑k, a k * ∑l, a l * f i j k l
private theorem w4_add (a : Fin s → ℝ) (f g : Fin s → Fin s → Fin s → Fin s → ℝ) :
    w4 a (fun i j k l => f i j k l+g i j k l) = w4 a f + w4 a g := by
  simp [w4,mul_add,sum_add_distrib]
private theorem w4_scale (a : Fin s → ℝ) (f : Fin s → Fin s → Fin s → Fin s → ℝ) (c : ℝ) :
    w4 a (fun i j k l => c*f i j k l) = c*w4 a f := by
  simp only [w4]; simp_rw [←mul_left_comm c,←mul_sum,←mul_left_comm c,←mul_sum,←mul_left_comm c,←mul_sum,←mul_left_comm c,←mul_sum]

private theorem typ0 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun _i _j _k _l => 1) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ1 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun i j _k _l => (if j=i then 1 else 0)) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ2 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun i _j k _l => (if k=i then 1 else 0)) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ3 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun i _j _k l => (if l=i then 1 else 0)) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ4 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun _i j k _l => (if k=j then 1 else 0)) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ5 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun _i j _k l => (if l=j then 1 else 0)) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ6 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun _i _j k l => (if l=k then 1 else 0)) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ7 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun i j k _l => (if k=i then (if j=i then 1 else 0) else 0)) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ8 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun i j _k l => (if l=i then (if j=i then 1 else 0) else 0)) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ9 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun i _j k l => (if l=i then (if k=i then 1 else 0) else 0)) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ10 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun _i j k l => (if l=j then (if k=j then 1 else 0) else 0)) = 0 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]


private theorem typ11 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun i j k l => (if l=k then (if j=i then 1 else 0) else 0)) = (∑i, (a i)^2)^2 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]
  simp only [← mul_assoc, ←sum_mul, ←sq]

private theorem typ12 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun i j k l => (if l=j then (if k=i then 1 else 0) else 0)) = (∑i, (a i)^2)^2 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]
  have aux (x : ℝ) : ∑i, a i*(x*a i) = (∑i,a i*a i)*x := by
    rw [sum_mul]; apply sum_congr rfl; intro i _; ring
  simp_rw [aux]
  simp only [mul_left_comm _ (∑i,a i*a i),←mul_sum,←sq]

private theorem typ13 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun i j k l => (if k=j then (if l=i then 1 else 0) else 0)) = (∑i, (a i)^2)^2 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]
  simp only [←mul_assoc,←sum_mul]
  simp only [mul_left_comm _ (∑i,a i*a i),←mul_sum,←sq]
  calc
    _ = (∑i, a i^2) * ∑i, a i^2 := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    _ = _ := (sq _).symm

private theorem typ14 (a : Fin s → ℝ) (ha : ∑i,a i=0) : w4 a (fun i j k l => (if l=i then (if k=i then (if j=i then 1 else 0) else 0) else 0)) = ∑i, (a i)^4 := by
  classical
  simp only [w4,mul_ite,mul_zero,mul_one,sum_ite_eq',sum_ite_eq,mem_univ,ite_true,
    sum_ite_irrel,Finset.sum_const_zero,←sum_mul,ha,zero_mul,mul_zero]
  apply sum_congr rfl; intro i _; ring

private theorem aggregate_kernel (p : ℕ → ℝ) (a : Fin s → ℝ) (ha : ∑i, a i=0) :
    w4 a (fun i j k l => p (({i} ∪ {j}) ∪ ({k} ∪ {l}) : Finset (Fin s)).card) =
    (p 1-7*p 2+12*p 3-6*p 4)*(∑i,(a i)^4) +
       3*(p 2-2*p 3+p 4)*(∑i,(a i)^2)^2 := by
  simp_rw [fourth_kernel p]
  simp only [w4_add,w4_scale, typ0 a ha,typ1 a ha,typ2 a ha,typ3 a ha,typ4 a ha,typ5 a ha,typ6 a ha,typ7 a ha,typ8 a ha,typ9 a ha,typ10 a ha,typ11 a ha,typ12 a ha,typ13 a ha,typ14 a ha]
  ring

theorem shellValue_fourth (r : ℕ) (a : Fin s → ℝ) (ha : ∑i,a i=0) :
    let p := inclusionProb s r
    (𝔼 S ∈ shell s r, (shellValue a S)^4) =
    (p 1-7*p 2+12*p 3-6*p 4)*(∑i,(a i)^4) +
       3*(p 2-2*p 3+p 4)*(∑i,(a i)^2)^2 := by
  classical
  let p := inclusionProb s r
  have h (S : Finset (Fin s)) : (shellValue a S)^4 =
      w4 a (fun i j k l => picks S (({i} ∪ {j}) ∪ ({k} ∪ {l}))) := by
    have mulsets (U V : Finset (Fin s)) : picks S (U ∪ V) = picks S U * picks S V := by
      simp only [picks,union_subset_iff]; split_ifs <;> norm_num <;> tauto
    simp only [w4,mulsets,shellValue,show (4:ℕ)=2+2 by decide,pow_add,pow_two,mul_sum,sum_mul]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro l _
    ring
  dsimp only
  rw [← aggregate_kernel p a ha]
  simp only [h,w4,expect_sum_comm,←mul_expect,picks_average,p]
end StructureCompetition.Angular.WeightedCube
