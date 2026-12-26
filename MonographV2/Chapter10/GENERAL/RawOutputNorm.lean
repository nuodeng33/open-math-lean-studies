import CenteredSection
namespace MF01.General
open Polynomial Set Filter SignBudget
open scoped Topology
noncomputable section
abbrev OutputAux (m:ℕ) := Coeff (2^m) × ℝ × ℝ × ℝ
def outLeading (m:ℕ) (y:Coeff (2^m)):ℝ := y (Fin.last (2^m))
def outCenter (m:ℕ) (y:Coeff (2^m)):ℝ :=
  y ⟨2^m-1,by have:=Nat.two_pow_pos m; omega⟩ / ((2^m:ℕ)*outLeading m y)
def outDomain (m:ℕ):Set (Coeff (2^m)) := {y|outLeading m y≠0}
def outAux (m:ℕ) (y:Coeff (2^m)):OutputAux m :=
  (y,outCenter m y,outLeading m y,(outLeading m y)⁻¹)
def outUnit (m:ℕ) (q:OutputAux m):P :=
  C q.2.2.2*(polyVec q.1).comp (X+C (-q.2.1))
theorem outDomain_open (m:ℕ):IsOpen (outDomain m) :=
  isOpen_ne.preimage (continuous_apply _)
theorem outAux_on (m:ℕ):ContinuousOn (outAux m) (outDomain m) := by
  have hl:Continuous (outLeading m):=continuous_apply _
  have hn:∀ y∈outDomain m,outLeading m y≠0:=fun _ hy=>hy
  have hn2 : (((2^m:ℕ):ℝ))≠0 := by exact_mod_cast (Nat.two_pow_pos m).ne'
  have hc:ContinuousOn (outCenter m) (outDomain m):=
    (continuous_apply _).continuousOn.div (continuousOn_const.mul hl.continuousOn)
      (fun y hy=>mul_ne_zero hn2 (hn y hy))
  exact continuousOn_id.prodMk (hc.prodMk (hl.continuousOn.prodMk (hl.continuousOn.inv₀ hn)))
theorem outUnit_smooth (m:ℕ):CoeffSmooth (outUnit m) := by
  unfold outUnit polyVec
  simp only [sum_comp,mul_comp,pow_comp,C_comp,X_comp]
  apply coeffSmooth_mul (coeffSmooth_C (by fun_prop))
  apply coeffSmooth_sum
  intro i _
  apply coeffSmooth_mul (coeffSmooth_C (by fun_prop))
  exact coeffSmooth_pow (coeffSmooth_add (coeffSmooth_const X) (coeffSmooth_C (by fun_prop))) _
theorem outLeading_raw {m:ℕ} (z:NormalizedSource m) :
    outLeading m (rawMap m z.val)=(centerExtract z).lambda := rfl
theorem outCenter_raw {m:ℕ} (z:NormalizedSource m) :
    outCenter m (rawMap m z.val)=(centerExtract z).a := rfl
theorem outUnit_raw {m:ℕ} (z:NormalizedSource m) (hm:2≤m) :
    outUnit m (outAux m (rawMap m z.val))=(centerExtract z).unitOutput m := by
  unfold outUnit outAux CenteredData.unitOutput
  dsimp only
  rw [outLeading_raw,outCenter_raw,rawMap_polyVec,centerExtract_output z hm]
  rfl
theorem outAux_raw_domain {m:ℕ} (z:RawWeights m) (hz:z∈fullDegree m) :
    rawMap m z∈outDomain m := hz
theorem outUnit_attainable {m:ℕ} (hm:2≤m) (y:Coeff (2^m))
    (hy:y∈outDomain m) (hr:y∈range (rawMap m)) :
    ∃ u d,topPlus u d m (outUnit m (outAux m y)) := by
  obtain ⟨z,rfl⟩:=hr
  let z' : NormalizedSource m := ⟨normalizedRaw m z,normalizedRaw_mem (show z∈fullDegree m from hy)⟩
  have he:rawMap m z'.val=rawMap m z:=rawMap_gauge m _ _ (fun k=>inv_ne_zero (actualScales_nonzero (show z∈fullDegree m from hy) k))
  rw [←he,outUnit_raw z' hm]
  exact ⟨(centerExtract z').u,(centerExtract z').d,unitOutput_topPlus _ _ (by omega) (normalizedLambda_nonzero z')⟩
theorem comp_shift_cancel (Pq Q:P) (a:ℝ) (h:Pq.comp (X+C (-a))=Q.comp (X+C (-a))) : Pq=Q := by
  have H:=congrArg (fun W:P=>W.comp (X+C a)) h
  simp only [comp_assoc,add_comp,X_comp,C_comp] at H
  have he:X+C a+C (-a)= (X:P) := by simp [map_neg]
  rw [he,comp_X,comp_X] at H
  exact H
theorem outUnit_unshift {m:ℕ} (y:Coeff (2^m)) (hy:y∈outDomain m) :
    C (outLeading m y)*outUnit m (outAux m y)=(polyVec y).comp (X+C (-outCenter m y)) := by
  unfold outUnit outAux
  dsimp only
  rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hy,map_one,one_mul]
#print axioms outUnit_smooth
#print axioms outUnit_attainable
#print axioms outUnit_unshift
end
end MF01.General
