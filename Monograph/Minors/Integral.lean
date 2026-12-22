module

public import Minors.Factor
import all MatrixCertificates.MultiplicationRank32Coefficients

/-! Exact integral derivative polynomials for the selected columns. -/
@[expose] public section

namespace MultiplicationBudget.Rank32.Minors
open Chart Polynomial
open scoped Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

noncomputable section

def intParameter (j : Fin 33) (i : Fin 35) : Jet ℤ[X] := mapJet C (jParam ℤ j i)

def tangentPoly (s : Shape) (j : Fin 33) : ℤ[X] :=
  (wire s (intParameter j) ⟨X,0⟩).slope

def intJac (s : Shape) : Matrix (Fin 33) (Fin 33) ℤ :=
  fun i j => (tangentPoly s j).coeff i.val

private structure JetBound where
  raw : Jet ℤ[X]
  cap : ℕ
  left : raw.val.natDegree ≤ cap
  right : raw.slope.natDegree ≤ cap

private instance : One JetBound := ⟨⟨1,0,by change (1:ℤ[X]).natDegree ≤ 0; simp,
  by change (0:ℤ[X]).natDegree ≤ 0; simp⟩⟩

private instance : Add JetBound := ⟨fun a b => ⟨a.raw+b.raw,max a.cap b.cap,
  (natDegree_add_le ..).trans (max_le_max a.left b.left),
  (natDegree_add_le ..).trans (max_le_max a.right b.right)⟩⟩

private instance : Mul JetBound := ⟨fun a b => ⟨a.raw*b.raw,a.cap+b.cap,
  natDegree_mul_le.trans (Nat.add_le_add a.left b.left),
  (natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add a.left b.right))
    (natDegree_mul_le.trans (Nat.add_le_add a.right b.left)))⟩⟩

private def measureJet (v : JetBound) : Budget := ⟨v.cap⟩

theorem tangent_degree (s : Shape) (j : Fin 33) : (tangentPoly s j).natDegree ≤ 32 := by
  let c := fun i => (⟨intParameter j i,0,(natDegree_C _).le,(natDegree_C _).le⟩ : JetBound)
  let x : JetBound := ⟨⟨X,0⟩,1,by simp,by simp⟩
  have h := wire_map s JetBound.raw (fun _ _ => rfl) (fun _ _ => rfl) c x
  have hm := wire_map s measureJet (fun _ _ => rfl) (fun _ _ => rfl) c x
  have he : (wire s c x).cap = 32 := by
    change (measureJet (wire s c x)).n = _
    rw [hm]
    exact no_overflow s
  have hb := (wire s c x).right
  rw [h,he] at hb
  exact hb

theorem tangent_eval (s : Shape) (i j : Fin 33) :
    (tangentPoly s j).eval (i.val:ℤ) = jac s ℤ i j := by
  let φ := evalRingHom (i.val:ℤ)
  have h := wire_map s (mapJet φ)
    (fun a b => by apply Jet.mk.injEq .. |>.mpr; exact ⟨map_add φ _ _,map_add φ _ _⟩)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      refine ⟨map_mul φ _ _,?_⟩
      change φ (a.val*b.slope + a.slope*b.val) = φ a.val * φ b.slope + φ a.slope * φ b.val
      simp) (intParameter j) (⟨X,0⟩ : Jet ℤ[X])
  have hc : mapJet φ ∘ intParameter j = jParam ℤ j := by
    funext k
    change Jet.mk (eval _ (C _)) (eval _ (C _)) = _
    rw [eval_C,eval_C]
  have hx : mapJet φ (⟨X,0⟩ : Jet ℤ[X]) = ⟨(i.val:ℤ),0⟩ := by
    change Jet.mk (eval _ X) (eval _ 0) = _
    rw [eval_X,eval_zero]
  rw [hc,hx] at h
  exact congrArg Jet.slope h

theorem grid_mul_intJac (s : Shape) : samplesGrid ℤ * intJac s = jac s ℤ := by
  ext i j
  rw [← tangent_eval,Polynomial.eval_eq_sum_range' ((tangent_degree s j).trans_lt
    (by decide : 32 < 33)),Matrix.mul_apply]
  simp only [samplesGrid,Matrix.vandermonde_apply,intJac]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (i.val:ℤ)^k*(tangentPoly s j).coeff k) 33]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm ..

theorem grid_mul_cast (s : Shape) (R : Type*) [CommRing R] :
    samplesGrid R * (Int.castRingHom R).mapMatrix (intJac s) = jac s R := by
  have h := congrArg (Int.castRingHom R).mapMatrix (grid_mul_intJac s)
  have hg : (Int.castRingHom R).mapMatrix (samplesGrid ℤ) = samplesGrid R := by
    ext i j
    simp [RingHom.mapMatrix_apply,samplesGrid,Matrix.vandermonde_apply]
  rwa [map_mul,hg,jac_map] at h

end
end MultiplicationBudget.Rank32.Minors
