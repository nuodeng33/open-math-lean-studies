import GaugeHomeo
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

/-- The normalized graph is exactly the original active gate-pivot equations,
with a nonzero final readout slot. No equations on the remaining raw slots. -/
theorem normalizedSource_iff (m : ℕ) (z : RawWeights m) :
    (z ∈ fullDegree m ∧ ∀ k, actualScales m z k = 1) ↔
    (∀ j<m, ∀ b<2, slots m z (2*j+b) (j+1)=1) ∧ slots m z (2*m) (m+1)≠0 := by
  constructor
  · intro hz
    let a : NormalizedSource m := ⟨z,hz⟩
    refine ⟨fun j hj b hb => normalized_pivots a hj hb,?_⟩
    rw [←normalized_readout_top a]
    exact hz.1
  · rintro ⟨hp,hr⟩
    have htop : ∀ j≤m, topWire (slots m z) j=1 := by
      intro j hj
      induction j with
      | zero => simp [topWire,wire]
      | succ j ih =>
        rw [topWire_succ]
        have h0 : slots m z (2*j) (j+1)=1 := by simpa using hp j (by omega) 0 (by decide)
        simp only [operandTop,add_zero,h0,
          hp j (by omega) 1 (by decide),ih (by omega),mul_one]
    refine ⟨?_,?_⟩
    · change (rawPoly m z).coeff (2^m) ≠ 0
      unfold rawPoly
      rw [readout_top,htop m le_rfl,mul_one]
      exact hr
    · intro k
      unfold actualScales
      split
      · rename_i hk
        unfold operandTop
        rw [show 2*(k/2)+k%2=k by omega,htop (k/2) (by omega),mul_one]
        simpa only [show 2*(k/2)+k%2=k by omega] using hp (k/2) (by omega) (k%2) (by omega)
      · rfl

abbrev isPivot (m : ℕ) (k : Fin (width m)) : Prop :=
  k.val/(m+2)<2*m ∧ k.val%(m+2)=k.val/(m+2)/2+1

abbrev FreeIndex (m : ℕ) := {k : Fin (width m) // ¬ isPivot m k}

def readoutIndex (m : ℕ) : Fin (width m) :=
  ⟨(m+2)*(2*m)+(m+1),by
    unfold width
    rw [Nat.mul_comm (2*m+1),Nat.mul_add]
    omega⟩

lemma readout_decode (m : ℕ) :
    (readoutIndex m).val/(m+2)=2*m ∧ (readoutIndex m).val%(m+2)=m+1 := by
  unfold readoutIndex
  simp [Nat.mul_add_div,Nat.div_eq_of_lt (show m+1<m+2 by omega),
    Nat.mod_eq_of_lt (show m+1<m+2 by omega)]

def freeReadoutIndex (m : ℕ) : FreeIndex m :=
  ⟨readoutIndex m,by unfold isPivot; rw [(readout_decode m).1]; omega⟩

lemma readout_slot (m : ℕ) (z : RawWeights m) :
    slots m z (2*m) (m+1)= z (readoutIndex m) := by
  unfold slots readoutIndex
  split
  · rfl
  · rename_i h
    exact False.elim (h (readoutIndex m).isLt)

lemma pivot_pred_iff (m : ℕ) (z : RawWeights m) :
    (∀ j<m, ∀ b<2, slots m z (2*j+b) (j+1)=1) ↔
      ∀ k : Fin (width m), isPivot m k → z k=1 := by
  constructor
  · intro h k hk
    let j:=k.val/(m+2)/2
    let b:=k.val/(m+2)%2
    have hj : j<m := by
      dsimp [j]
      have hh := hk.1
      omega
    have hb : b<2 := Nat.mod_lt _ (by decide)
    have hrow : 2*j+b=k.val/(m+2) := Nat.div_add_mod _ _
    have hcol : j+1=k.val%(m+2) := hk.2.symm
    have hh := h j hj b hb
    rw [hrow,hcol] at hh
    exact (congrFun (encode_slots_exact m z) k).symm.trans hh
  · intro h j hj b hb
    let k : Fin (width m) := ⟨(m+2)*(2*j+b)+(j+1),by
      unfold width; rw [Nat.mul_comm (2*m+1)]
      have hi : j+1<m+2 := by omega
      exact (Nat.add_lt_add_left hi _).trans_le
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega))⟩
    have hk : isPivot m k := by
      unfold isPivot k
      simp [Nat.mul_add_div,Nat.div_eq_of_lt (show j+1<m+2 by omega),
        Nat.mod_eq_of_lt (show j+1<m+2 by omega),show (2*j+b)/2=j by omega,
        show 2*j+b<2*m by omega]
    have he : slots m z (2*j+b) (j+1) = z k := by
      unfold slots
      split
      · rfl
      · rename_i hbad
        exact False.elim (hbad k.isLt)
    exact he.trans (h k hk)

theorem normalized_free_iff (m : ℕ) (z : RawWeights m) :
    (z ∈ fullDegree m ∧ ∀ k, actualScales m z k = 1) ↔
    (∀ k, isPivot m k → z k=1) ∧ z (readoutIndex m)≠0 := by
  rw [normalizedSource_iff,pivot_pred_iff,readout_slot]

abbrev FreeSource (m : ℕ) := {z : FreeIndex m → ℝ // z (freeReadoutIndex m) ≠ 0}

def freeToRaw (m : ℕ) (z : FreeSource m) : RawWeights m :=
  fun k => if h : isPivot m k then 1 else z.val ⟨k,h⟩

/-- Exact independent normalized row coordinates, except the nonzero final
readout coefficient. Padding indices remain free. -/
def normalizedFreeEquiv (m : ℕ) : NormalizedSource m ≃ FreeSource m where
  toFun z := ⟨fun k => z.val k.val, (normalized_free_iff m z.val).mp z.property |>.2⟩
  invFun z := ⟨freeToRaw m z,(normalized_free_iff m _).mpr
    ⟨fun k hk => by simp [freeToRaw,hk],by
      have h : ¬isPivot m (readoutIndex m) := (freeReadoutIndex m).property
      unfold freeToRaw
      rw [dite_eq_right h]
      exact z.property⟩⟩
  left_inv z := by
    apply Subtype.ext
    funext k
    change (if isPivot m k then 1 else z.val k) = z.val k
    split
    · rename_i hk
      exact ((normalized_free_iff m z.val).mp z.property).1 k hk |>.symm
    · rfl
  right_inv z := by
    apply Subtype.ext
    funext k
    simp [freeToRaw,k.property]

def normalizedFreeHomeo (m : ℕ) : NormalizedSource m ≃ₜ FreeSource m where
  toEquiv := normalizedFreeEquiv m
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun k => (continuous_apply k.val).comp continuous_subtypeVal
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    unfold freeToRaw
    split
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_subtypeVal

def fullDegreeFreeHomeo (m : ℕ) : {z : RawWeights m // z ∈ fullDegree m} ≃ₜ
    (FreeSource m × ScaleSource m) :=
  (rawNormalizationHomeo m).trans ((normalizedFreeHomeo m).prodCongr (Homeomorph.refl _))

end
end MF01.General
