import SegmentTransfer.Generic
import SegmentTransfer.Rows

/-! Rescaling is a change of tangent direction. The physical multiplier
for an actual chain only depends on its long start. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

def factor (η : ℝ) (c : Fin (S m)) (l : Fin (M m i)) (t : ℕ) : ℝ :=
  η ^ (zStart m i c 0 l.val -
    zStart m i c ⟨min t (tail m),Nat.lt_succ_of_le (min_le_right _ _)⟩ l.val)

lemma factor_zero (η : ℝ) (c : Fin (S m)) (l : Fin (M m i)) : factor η c l 0 = 1 := by
  simp [factor]

lemma factor_fin (η : ℝ) (c : Fin (S m)) (l : Fin (M m i)) (t : Fin (tail m + 1)) :
    factor η c l t.val = η ^ (zStart m i c 0 l.val - zStart m i c t l.val) := by
  have he : (⟨min t.val (tail m),Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (tail m+1)) = t :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ t.isLt))
  rw [factor,he]

lemma factor_law (h : Setup m i) (η : ℝ) (c : Fin (S m)) (l : Fin (M m i))
    (t : Fin (tail m + 1)) :
    η ^ (R m i - zStart m i c 0 l.val) * factor η c l t.val =
      η ^ (R m i - zStart m i c t l.val) := by
  have hle : zStart m i c t l.val ≤ zStart m i c 0 l.val := by
    induction t using Fin.induction with
    | zero => exact le_rfl
    | succ s ih =>
      have hs := zStart_add_jumpGamma h c s l.val
      omega
  have hcap : zStart m i c 0 l.val ≤ R m i :=
    owner_cap h (l,.inl (c,0))
  rw [factor_fin,← pow_add]
  congr 1
  omega

def scaled (η : ℝ) (v : Ctrl m i spec) : Ctrl m i spec
  | .layerF k c l t => factor η c l (k.val - K m) * v (.layerF k c l t)
  | .layerG k c l t => factor η c l ((k.val+1) - K m) * v (.layerG k c l t)
  | .finalRead c l t => factor η c l (tail m) * v (.finalRead c l t)
  | .diagPiece c s l j => factor η c l s.val * v (.diagPiece c s l j)
  | p => v p

lemma scaled_clean (η : ℝ) {v : Ctrl m i spec} (hv : v ∈ clean m i spec) :
    scaled η v ∈ clean m i spec := ⟨hv.1,hv.2.1,hv.2.2⟩

lemma scaled_chain (η a b : ℝ) (cert : TemplateCert i) (v : Ctrl m i cert.spec)
    (c : Fin (S m)) (l : Fin (M m i)) :
    tangent (chainReg m i cert.spec a b (K m) c l) (scaled η v) =
      tangent (chainReg m i cert.spec a b (K m) c l) v := by
  let w := scaled η v - v
  have hF : ∀ (k : Fin (stop m)), k.val < K m → ∀ c l t, w (.layerF k c l t) = 0 := by
    intro k hk c l t
    simp [w,scaled,Nat.sub_eq_zero_of_le hk.le,factor_zero]
  have hG : ∀ (k : Fin (stop m)), k.val < K m → ∀ c l t, w (.layerG k c l t) = 0 := by
    intro k hk c l t
    simp [w,scaled,Nat.sub_eq_zero_of_le (show k.val+1 ≤ K m from hk),factor_zero]
  have hz := tangent_chainReg_zero_of_lt (α := a) (β := b) cert.wf (v := w)
    (by simp [w,scaled]) (by simp [w,scaled]) (by simp [w,scaled]) (by simp [w,scaled])
    (K m) (Nat.sub_le _ _) hF hG (fun s hs => by unfold K at hs; omega) c l
  ext d
  have he := congrArg (fun p : ℝ[X] => p.coeff d) hz
  simpa only [w,coeff_tangent,map_sub,coeff_zero,sub_eq_zero] using he

lemma scaled_F (h : Setup m i) (η a b : ℝ) (v : Ctrl m i spec)
    (c : Fin (S m)) (l : Fin (M m i)) (s : Fin (tail m + 1)) :
    tangent (readF m i spec a b (K m+s.val) c l) (scaled η v) =
      C (factor η c l s.val) * tangent (readF m i spec a b (K m+s.val) c l) v := by
  unfold readF
  have hn : K m+s.val ≠ 0 := by have := K_pos h; omega
  split_ifs with hk
  · rw [tan_sum,tan_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split
    · rw [tan_var,tan_var]
      simp [scaled,mul_assoc]
    · rw [tan_zero,tan_zero,mul_zero]
  · have hs : s.val = tail m := by have := K_stop h;omega
    rw [tan_sum,tan_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tan_var,tan_var]
    simp [scaled,hs,mul_assoc]

lemma scaled_G (η a b : ℝ) (v : Ctrl m i spec)
    (c : Fin (S m)) (l : Fin (M m i)) (s : Fin (tail m + 1)) (hs : s.val ≠ 0) :
    tangent (readG m i spec a b (K m+(s.val-1)) c l) (scaled η v) =
      C (factor η c l s.val) * tangent (readG m i spec a b (K m+(s.val-1)) c l) v := by
  unfold readG
  split
  · rw [tan_sum,tan_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split
    · rw [tan_var,tan_var]
      have he : K m + (s.val-1) + 1 - K m = s.val := by omega
      simp only [scaled,he,map_mul,mul_assoc]
    · rw [tan_zero,tan_zero,mul_zero]
  · rw [tan_zero,tan_zero,mul_zero]

lemma scaled_head (η a b : ℝ) (cert : TemplateCert i) (v : Ctrl m i cert.spec)
    (c : Fin (S m)) (l : Fin (M m i)) (s : Fin (tail m+1)) :
    tangent (headPart m i cert.spec a b c s l) (scaled η v) =
      C (factor η c l s.val) * tangent (headPart m i cert.spec a b c s l) v := by
  unfold headPart
  split_ifs with hs
  · rw [scaled_chain η a b cert,hs,factor_zero,map_one,one_mul]
  · dsimp only
    rw [tan_fixed,tan_fixed,scaled_G η a b v c l s hs]
    ring

lemma scaled_diag (η : ℝ) (v : Ctrl m i spec)
    (c : Fin (S m)) (l : Fin (M m i)) (s : Fin (tail m+1)) :
    tangent (diagPiecePoly m i spec c s l) (scaled η v) =
      C (factor η c l s.val) * tangent (diagPiecePoly m i spec c s l) v := by
  unfold diagPiecePoly
  rw [tan_sum,tan_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split
  · rw [tan_var,tan_var]
    simp only [scaled,map_mul,mul_assoc]
  · rw [tan_zero,tan_zero,mul_zero]

lemma scaled_piece (h : Setup m i) (η a b : ℝ) (cert : TemplateCert i) (v : Ctrl m i cert.spec)
    (c : Fin (S m)) (l : Fin (M m i)) (s : Fin (tail m+1)) :
    tangent (piece m i cert.spec a b c s l) (scaled η v) =
      C (factor η c l s.val) * tangent (piece m i cert.spec a b c s l) v := by
  unfold piece
  simp only [tangent_add,scaled_head η a b cert,scaled_F h,scaled_diag,mul_add]

lemma scaled_free (η a b : ℝ) (v : Ctrl m i spec) (c : Fin (S m)) (l : Fin (M m i)) :
    tangent (freeSide m i spec a b c l) (scaled η v) =
      tangent (freeSide m i spec a b c l) v := by
  unfold freeSide
  rw [tangent_add,tangent_add]
  congr 1
  · rw [tan_sum,tan_sum]
    refine Finset.sum_congr rfl fun reg _ => ?_
    rw [tan_var,tan_var]
    rfl
  · rw [tan_sum,tan_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rw [tan_var,tan_var]
      rfl
    · rw [tan_zero,tan_zero]

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
