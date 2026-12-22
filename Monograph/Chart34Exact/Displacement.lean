module

public import Chart34Exact.Factor

/-! Exact differences in the ring modulo 101 squared recover the first variation. -/

@[expose] public section

namespace MultiplicationBudget.Chart.Exact34
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


abbrev Square := ZMod (101*101)

/-- Substitute e for the formal first-order variable. -/
def substJet (e : Square) (z : Jet ℕ) : Square := z.val + e*z.slope

lemma subst_add (e : Square) (z w : Jet ℕ) :
    substJet e (z+w) = substJet e z + substJet e w := by
  change (↑(z.val+w.val) : Square) + e*↑(z.slope+w.slope) = _
  simp only [substJet,Nat.cast_add]
  ring

lemma subst_mul (e : Square) (he : e*e=0) (z w : Jet ℕ) :
    substJet e (z*w) = substJet e z * substJet e w := by
  change (↑(z.val*w.val) : Square) + e*↑(z.val*w.slope+z.slope*w.val) = _
  simp only [substJet,Nat.cast_add,Nat.cast_mul]
  linear_combination -(z.slope:Square)*w.slope*he

def shift (e : Square) (j : Fin 33) (k : Fin 34) : Square :=
  point k + if k=active j then e else 0

lemma shifted_eval (e : Square) (he : e*e=0) (i j : Fin 33) :
    circuit (shift e j) (i.val:Square) =
      substJet e (circuit (paramJet ℕ j) ⟨i.val,0⟩) := by
  have h := circuit_map (substJet e) (subst_add e) (subst_mul e he)
    (paramJet ℕ j) (⟨i.val,0⟩ : Jet ℕ)
  have hp : substJet e ∘ paramJet ℕ j=shift e j := by
    funext k
    by_cases h : k=active j <;> simp [substJet,shift,paramJet,h]
  rw [hp,show substJet e ⟨i.val,0⟩=i.val by simp [substJet]] at h
  exact h.symm

def delta (i j : Fin 33) : Square :=
  circuit (shift 101 j) (i.val:Square) - circuit (fun k => (point k:Square)) (i.val:Square)

theorem delta_eq (i j : Fin 33) :
    delta i j = 101*(sampleJac ℕ i j:Square) := by
  have hs : shift 0 j = fun k => (point k:Square) := by funext k; simp [shift]
  rw [delta,←hs,shifted_eval 101 (by decide +kernel),shifted_eval 0 (by simp)]
  simp [substJet,sampleJac]

theorem delta_val (i j : Fin 33) :
    (delta i j).val = 101*(sampleJac ℕ i j % 101) := by
  rw [delta_eq,show 101*(sampleJac ℕ i j:Square)=((101*sampleJac ℕ i j:ℕ):Square)
    by simp, ZMod.val_natCast,Nat.mul_mod_mul_left]

theorem divisible (i j : Fin 33) : 101 ∣ (delta i j).val := by
  rw [delta_val]
  exact dvd_mul_right _ _

def differenceMatrix : M33 Mod := fun i j => ((delta i j).val / 101:ℕ)

theorem difference_is_jet : differenceMatrix = sampleJac Mod := by
  have hm := sampleJac_map (Nat.castRingHom Mod)
  ext i j
  have he : (sampleJac ℕ i j:Mod) = sampleJac Mod i j := congrFun (congrFun hm i) j
  rw [←he,differenceMatrix,delta_val,Nat.mul_div_cancel_left _ (by decide : 0<101)]
  exact ZMod.natCast_mod _ _

end MultiplicationBudget.Chart.Exact34
