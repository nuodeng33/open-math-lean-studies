module

public import Chart34Exact.Factor

/-! Integer tangent polynomials for the 33 active columns of the 34-weight chart. -/

@[expose] public section

namespace MultiplicationBudget.Chart.Exact34
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


noncomputable section

def coefficientJet (j : Fin 33) (k : Fin 34) : Jet ℤ[X] := mapJet C (paramJet ℤ j k)

def tangentPoly (j : Fin 33) : ℤ[X] := (circuit (coefficientJet j) ⟨X,0⟩).slope

def integralJac : M33 ℤ := fun i j => (tangentPoly j).coeff i.val

private structure Capped where
  jet : Jet ℤ[X]
  cap : ℕ
  value_le : jet.val.natDegree≤cap
  slope_le : jet.slope.natDegree≤cap

private instance : One Capped := ⟨⟨1,0,by change (1:ℤ[X]).natDegree≤0; simp,
  by change (0:ℤ[X]).natDegree≤0; simp⟩⟩

private instance : Add Capped := ⟨fun a b => ⟨a.jet+b.jet,max a.cap b.cap,
  (natDegree_add_le ..).trans (max_le_max a.value_le b.value_le),
  (natDegree_add_le ..).trans (max_le_max a.slope_le b.slope_le)⟩⟩

private instance : Mul Capped := ⟨fun a b => ⟨a.jet*b.jet,a.cap+b.cap,
  natDegree_mul_le.trans (Nat.add_le_add a.value_le b.value_le),
  (natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add a.value_le b.slope_le))
    (natDegree_mul_le.trans (Nat.add_le_add a.slope_le b.value_le)))⟩⟩

private structure Size where
  n : ℕ

private instance : One Size := ⟨⟨0⟩⟩
private instance : Add Size := ⟨fun x y => ⟨max x.n y.n⟩⟩
private instance : Mul Size := ⟨fun x y => ⟨x.n+y.n⟩⟩
private def size (q : Capped) : Size := ⟨q.cap⟩

theorem tangent_degree (j : Fin 33) : (tangentPoly j).natDegree ≤ 32 := by
  let w := fun i => (⟨coefficientJet j i,0,(natDegree_C _).le,(natDegree_C _).le⟩ : Capped)
  let x : Capped := ⟨⟨X,0⟩,1,by simp,by simp⟩
  have hv := circuit_map Capped.jet (fun _ _ => rfl) (fun _ _ => rfl) w x
  have hc : (circuit w x).cap = 32 := by
    change (size (circuit w x)).n = _
    rw [circuit_map size (fun _ _ => rfl) (fun _ _ => rfl)]
    change (circuit (fun _ => (⟨0⟩:Size)) ⟨1⟩).n = 32
    decide +kernel
  have hb := (circuit w x).slope_le
  rw [hv,hc] at hb
  exact hb

theorem tangent_eval (i j : Fin 33) : (tangentPoly j).eval (i.val:ℤ) = sampleJac ℤ i j := by
  let φ := evalRingHom (i.val:ℤ)
  have h := circuit_map (mapJet φ)
    (fun a b => by apply Jet.mk.injEq .. |>.mpr; exact ⟨map_add φ _ _,map_add φ _ _⟩)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      refine ⟨map_mul φ _ _,?_⟩
      change φ (a.val*b.slope+a.slope*b.val) = φ a.val * φ b.slope + φ a.slope * φ b.val
      simp) (coefficientJet j) (⟨X,0⟩ : Jet ℤ[X])
  have hw : mapJet φ ∘ coefficientJet j = paramJet ℤ j := by
    funext k
    change Jet.mk (eval _ (C _)) (eval _ (C _)) = _
    rw [eval_C,eval_C]
  have hx : mapJet φ (⟨X,0⟩ : Jet ℤ[X]) = ⟨(i.val:ℤ),0⟩ := by
    change Jet.mk (eval _ X) (eval _ 0) = _
    rw [eval_X,eval_zero]
  rw [hw,hx] at h
  exact congrArg Jet.slope h

theorem sample_over_integers : evaluationGrid ℤ * integralJac = sampleJac ℤ := by
  ext i j
  rw [← tangent_eval,Polynomial.eval_eq_sum_range' ((tangent_degree j).trans_lt
    (by decide : 32 < 33)),Matrix.mul_apply]
  simp only [evaluationGrid,Matrix.vandermonde_apply,integralJac]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (i.val:ℤ)^k*(tangentPoly j).coeff k) 33]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm ..

theorem sample_cast (R : Type*) [CommRing R] :
    evaluationGrid R * (Int.castRingHom R).mapMatrix integralJac = sampleJac R := by
  have he := congrArg (Int.castRingHom R).mapMatrix sample_over_integers
  have hg : (Int.castRingHom R).mapMatrix (evaluationGrid ℤ) = evaluationGrid R := by
    ext i j
    simp [RingHom.mapMatrix_apply,evaluationGrid,Matrix.vandermonde_apply]
  rwa [map_mul,hg,sampleJac_map] at he

theorem coefficient_factor : (87:Mod) * (integralJac.det:Mod) = (sampleJac Mod).det := by
  have h := congrArg Matrix.det (sample_cast Mod)
  rw [Matrix.det_mul, grid_residue, ←RingHom.map_det] at h
  exact h

end

end MultiplicationBudget.Chart.Exact34
