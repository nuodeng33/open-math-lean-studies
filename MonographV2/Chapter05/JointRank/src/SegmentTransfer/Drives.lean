import SegmentTransfer.OffSupport
import SegmentTransfer.StepSpan

/-! A tangent direction for one ordered pair. Each packet has independent
readouts on both the old and the enlarged list. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

structure Initial (m : ℕ) (i : Fin 8) where
  a : Fin (J m i) → Fin (J m i) → ℕ → ℕ → ℝ
  b : Fin (J m i) → Fin (J m i) → ℕ → ℕ → ℝ
  f : Fin (S m) → Fin (J m i) → ℕ → ℝ

abbrev Plans (m : ℕ) (i : Fin 8) := Fin (S m) → ℕ → Packet m i
abbrev FreePlan (m : ℕ) (i : Fin 8) := Fin (S m) → Weights m i

def drive (spec : TemplateSpec) (l r : Fin (M m i)) (x : Initial m i)
    (w : Plans m i) (z : FreePlan m i) : Ctrl m i spec
  | .tmpl1 q j k p u t => if q=l ∧ p=r then x.a j u k.val t.val else 0
  | .tmpl2 q j k p u t => if q=l ∧ p=r then x.b j u k.val t.val else 0
  | .tmplRead c q p u t => if q=l ∧ p=r then x.f c u t.val else 0
  | .layerF k c q t => if q=l then fromCopy r (w c (k.val-1)).2 t else 0
  | .layerG k c q t => if q=l then fromCopy r (w c k.val).1 t else 0
  | .finalRead c q t => if q=l then fromCopy r (w c (stop m-1)).2 t else 0
  | .freeRead c q t => if q=l then fromCopy r (z c) t else 0
  | _ => 0

lemma drive_mem (spec : TemplateSpec) (l r : Fin (M m i)) (x : Initial m i)
    (w : Plans m i) (z : FreePlan m i) :
    drive spec l r x w z ∈ pairSpace spec l r := by
  intro t ht
  cases t <;> simp only [drive,allowed,fromCopy] at ht ⊢ <;>
    first | contradiction | (split_ifs at ht <;> first | contradiction | assumption | exact ⟨by assumption, by assumption⟩)

variable {a b : ℝ} {l r : Fin (M m i)}

lemma drive_F (spec : TemplateSpec) (a b : ℝ) (l r : Fin (M m i))
    (x : Initial m i) (w : Plans m i) (z : FreePlan m i)
    (k : ℕ) (hk : k < stop m) (c : Fin (S m)) :
    tangent (readF m i spec a b (k+1) c l) (drive spec l r x w z) =
      linearRead spec a b r (k+1) (w c k).2 := by
  unfold readF linearRead
  split_ifs with ht
  · contradiction
  · rw [tan_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [tan_var]
      simp [drive]
    · exact tan_zero _
  · have he : k+1 = stop m := by omega
    rw [tan_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hlt : t.val < n m i (k+1) := by rw [he,n_stop];exact t.isLt
    rw [ite_eq_left hlt,tan_var]
    simp [drive,show stop m - 1 = k by omega]

lemma drive_G (spec : TemplateSpec) (a b : ℝ) (l r : Fin (M m i))
    (x : Initial m i) (w : Plans m i) (z : FreePlan m i)
    (k : ℕ) (hk : k < stop m) (c : Fin (S m)) :
    tangent (readG m i spec a b k c l) (drive spec l r x w z) =
      linearRead spec a b r k (w c k).1 := by
  rw [readG,dite_eq_left hk,tan_sum,linearRead]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [tan_var]
    simp [drive]
  · exact tan_zero _

lemma drive_short (h : Setup m i) (spec : TemplateSpec) (hr : theta a b l.val = 0)
    (r : Fin (M m i)) (x : Initial m i) (w : Plans m i) (z : FreePlan m i)
    (c : Fin (S m)) (s : Fin (tail m)) :
    tangent (piece m i spec a b c s.succ l) (drive spec l r x w z) =
      block spec a b r (K m+s.val) (w c (K m+s.val)) := by
  have hk : K m + s.val < stop m := by rw [← K_stop h]; omega
  have hge : ¬ K m + s.val < K m := by omega
  rw [piece,tangent_add,diag_zero c s.succ l (fun _ => rfl),add_zero,tangent_add,headPart]
  simp only [Fin.val_succ,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
  rw [← Nat.add_assoc (K m) s.val 1, tan_fixed,drive_G _ _ _ _ _ _ _ _ _ hk,drive_F _ _ _ _ _ _ _ _ _ hk,
      layerD,ite_eq_right hge,hr,map_zero,zero_mul,sub_zero,map_one,one_mul,zero_add]
  rfl

lemma drive_free (spec : TemplateSpec) (a b : ℝ) (l r : Fin (M m i))
    (x : Initial m i) (w : Plans m i) (z : FreePlan m i) (c : Fin (S m)) :
    tangent (freeSide m i spec a b c l) (drive spec l r x w z) =
      linearRead spec a b r (stop m) (z c) := by
  rw [freeSide,tangent_add,tan_sum,tan_sum,linearRead]
  have hz : ∀ e, (drive spec l r x w z) (.diagFree c l e) = 0 := fun _ => rfl
  simp only [tan_var, n_stop, Fin.isLt, ↓reduceIte]
  have haux : ∀ j : Fin (U m i / M m i + 1),
      tangent (if j.val * M m i < U m i then
        (MvPolynomial.X (ParamIdx.diagFree c l j) : Param (ParamIdx m i spec)) •
          diagBasis m i spec j.val else 0) (drive spec l r x w z) = 0 := by
    intro j
    split
    · exact tangent_smul_X_eq_zero _ (hz j)
    · exact tan_zero _
  simp only [haux,Finset.sum_const_zero,add_zero]
  simp [drive]

def acc (spec : TemplateSpec) (a b : ℝ) (c : Fin (S m)) (l : Fin (M m i))
    (v : Ctrl m i spec) (k : ℕ) :=
  tangent (chainReg m i spec a b k c l) v + tangent (readF m i spec a b k c l) v

lemma drive_long (spec : TemplateSpec) (hl : theta a b l.val = 0)
    (r : Fin (M m i)) (x : Initial m i) (w : Plans m i) (z : FreePlan m i)
    (c : Fin (S m)) (k : ℕ) (hk : k ≤ K m) :
    acc spec a b c l (drive spec l r x w z) k =
      X ^ spread m i k * acc spec a b c l (drive spec l r x w z) 0 +
        piled spec a b r (w c) k := by
  induction k with
  | zero => simp [spread,piled]
  | succ k ih =>
    have ht : k < K m := hk
    have hs : k < stop m := ht.trans_le (Nat.sub_le _ _)
    have he : acc spec a b c l (drive spec l r x w z) (k+1) =
        X ^ e m i k * acc spec a b c l (drive spec l r x w z) k +
          block spec a b r k (w c k) := by
      unfold acc
      rw [long_step ht c l (show drive spec l r x w z .eps = 0 from rfl),
        drive_G _ _ _ _ _ _ _ _ _ hs,drive_F _ _ _ _ _ _ _ _ _ hs,
        layerA,ite_eq_left ht,layerD,ite_eq_left ht,hl]
      simp only [map_zero,zero_mul,zero_add,sub_zero,map_one,one_mul]
      rw [add_assoc]
      rfl
    rw [he,ih ht.le,spread_succ,piled,pow_add]
    ring

lemma drive_long_piece (spec : TemplateSpec) (hl : theta a b l.val = 0)
    (r : Fin (M m i)) (x : Initial m i) (w : Plans m i) (z : FreePlan m i)
    (c : Fin (S m)) :
    tangent (piece m i spec a b c 0 l) (drive spec l r x w z) =
      X ^ spread m i (K m) * acc spec a b c l (drive spec l r x w z) 0 +
        piled spec a b r (w c) (K m) := by
  rw [piece,tangent_add,diag_zero c 0 l (fun _ => rfl),add_zero,tangent_add,headPart,
    Fin.val_zero,ite_eq_left rfl]
  exact drive_long spec hl r x w z c _ le_rfl

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
