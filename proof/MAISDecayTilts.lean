module

public import MAISCosetSelection
public import MAISDecayReadout

@[expose] public section

/-! The last two rows of the S₅ table. Each exact count below is
kernel-evaluated over all 120 permutations. No external number table
or identification of the two stabilizers is assumed. -/
namespace MAIS.CosetSelection
open MAIS.Decay

/-- False: fixes 0. True: preserves the unordered pair {0,1}. -/
def marked (pair : Bool) (s : S5) : Prop :=
  if pair then (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 1 = 0) else s 0 = 0

instance (p : Bool) (s : S5) : Decidable (marked p s) := by unfold marked; infer_instance

def boost (p : Bool) : ℕ := if p then 21 else 36
def idx (p : Bool) : ℕ := if p then 10 else 5

def tiltWeight (p : Bool) (s : S5) : ℕ :=
  (if marked p s then boost p else 1) * (if even s then 49 else 1)

def markedWeight (p : Bool) : ℕ :=
  ∑ s ∈ permutations, if marked p s then tiltWeight p s else 0

def tieCount (p : Bool) : ℕ :=
  ∑ s ∈ permutations, if marked p s ∧ even s then 1 else 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem tilt_totals (p : Bool) :
    totalWeight (tiltWeight p) = (if p then 9000 else 24000) ∧
    markedWeight p = (if p then 6300 else 21600) ∧
    evenWeight (tiltWeight p) = (if p then 8820 else 23520) ∧
    tieCount p = (if p then 6 else 12) := by
  cases p <;> decide

noncomputable section

def tiltScore (p : Bool) (s : S5) : ℝ :=
  Real.log (boost p) * ((if marked p s then 1 else 0) - 1 / (idx p : ℝ)) +
    parityScore (Real.log 49) s

def tiltOffset (p : Bool) : ℝ :=
  -(Real.log (boost p) / idx p + Real.log 49 / 2)

def tiltLaw (p : Bool) (s : S5) : ℝ :=
  Real.exp (tiltScore p s) / ∑ t, Real.exp (tiltScore p t)

theorem tiltScore_exp (p : Bool) (s : S5) :
    Real.exp (tiltScore p s) = Real.exp (tiltOffset p) * tiltWeight p s := by
  have h : (0:ℝ) < boost p := by cases p <;> norm_num [boost]
  have he : tiltScore p s = tiltOffset p +
      ((if marked p s then Real.log (boost p) else 0) + (if even s then Real.log 49 else 0)) := by
    unfold tiltScore tiltOffset parityScore
    split_ifs <;> ring
  rw [he,Real.exp_add,Real.exp_add]
  unfold tiltWeight
  split_ifs <;> simp [Real.exp_log h,Real.exp_log (by norm_num : (0:ℝ)<49)]

theorem permutations_eq_univ : permutations = Finset.univ :=
  congrArg (@Finset.univ S5) (Subsingleton.elim fintypePerm inferInstance)

theorem tiltLaw_eq (p : Bool) (s : S5) :
    tiltLaw p s = (tiltWeight p s : ℝ) / totalWeight (tiltWeight p) := by
  unfold tiltLaw
  simp only [tiltScore_exp,← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
  unfold totalWeight
  rw [Nat.cast_sum,permutations_eq_univ]

theorem tilt_balance (p : Bool) :
    (∑ s, if even s then tiltLaw p s else 0) = 49/50 ∧
    (∑ s, if marked p s then tiltLaw p s else 0) =
      1 - 1/100*(idx p : ℝ)*Real.sqrt ((idx p : ℝ)-1) ∧
    tiltLaw p 1 = (if p then 343/3000 else 147/2000) := by
  obtain ⟨hd,hm,he,_⟩ := tilt_totals p
  have H (P : S5 → Prop) [DecidablePred P] :
      (∑ s, if P s then tiltLaw p s else 0) =
      ((∑ s ∈ permutations, if P s then tiltWeight p s else 0 : ℕ) : ℝ) /
        totalWeight (tiltWeight p) := by
    rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr permutations_eq_univ.symm
    intro s _
    by_cases h : P s <;> simp only [tiltLaw_eq,h,if_true,if_false,Nat.cast_zero,zero_div]
  rw [H even,H (marked p),tiltLaw_eq,hd]
  unfold markedWeight at hm
  unfold evenWeight at he
  have h4 : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have h9 : Real.sqrt 9 = 3 := by rw [show (9:ℝ) = 3^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hm,he]
  have ht : tiltWeight p 1 = if p then 1029 else 1764 := by cases p <;> decide
  rw [ht]
  cases p <;> norm_num [idx,h4,h9]

theorem tilt_top (p : Bool) (s : S5) :
    tiltScore p s ≤ tiltScore p 1 ∧
    (tiltScore p s = tiltScore p 1 ↔ marked p s ∧ even s) := by
  have hm : marked p 1 := by cases p <;> decide
  have ht : 0 < Real.log (boost p) := Real.log_pos (by cases p <;> norm_num [boost])
  have hb : 0 < Real.log 49 := Real.log_pos (by norm_num)
  unfold tiltScore parityScore
  by_cases hu : marked p s <;> by_cases hv : even s <;>
    simp [hu,hv,hm] <;> constructor <;> linarith

def errorEquiv (a b : S5) : S5 ≃ S5 where
  toFun := error a b
  invFun := fun s => a*s*b
  left_inv := by intro c; simp [error,mul_assoc]
  right_inv := by intro c; simp [error,mul_assoc]

theorem tilt_readout {ι : Type*} [Fintype ι] (p : Bool) (x : Weights ι S5)
    (hx : ∀ a b c, networkLogits x.1 x.2.1 x.2.2 a b c = tiltScore p (error a b c))
    (a b : S5) :
    (∀ c, networkLogits x.1 x.2.1 x.2.2 a b c ≤ networkLogits x.1 x.2.1 x.2.2 a b (a*b)) ∧
    (∑ c, if networkLogits x.1 x.2.1 x.2.2 a b c = networkLogits x.1 x.2.1 x.2.2 a b (a*b)
      then 1 else 0 : ℕ) = (if p then 6 else 12) ∧
    predictor x a b (a*b) = (if p then 343/3000 else 147/2000) := by
  simp only [predictor,hx,error_correct]
  refine ⟨fun c => (tilt_top p _).1,?_,?_⟩
  · refine Eq.trans ?_ (tilt_totals p).2.2.2
    unfold tieCount
    rw [permutations_eq_univ]
    apply Fintype.sum_equiv (errorEquiv a b)
    intro c
    simp only [(tilt_top p _).2]
    rfl
  · refine Eq.trans ?_ (tilt_balance p).2.2
    unfold tiltLaw
    congr 1
    exact Fintype.sum_equiv (errorEquiv a b) _ _ (fun _ => rfl)

#print axioms tilt_totals
#print axioms tilt_balance
#print axioms tilt_readout
end
end MAIS.CosetSelection
