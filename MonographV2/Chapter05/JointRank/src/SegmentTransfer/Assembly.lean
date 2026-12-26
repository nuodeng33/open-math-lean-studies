import SegmentTransfer.Scaling

/-! From separate pieces to the actual derivative of the paid program. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

lemma weighted_telescoping {k : ℕ} (F G : Fin (k+1) → ℝ[X])
    (h₀ : F 0 = G 0) (hs : ∀ s : Fin k, F s.succ = F s.castSucc + G s.succ) :
    F (Fin.last k) = ∑ t, G t := by
  have h := Fin.sum_univ_succ F
  rw [Fin.sum_univ_castSucc F,h₀] at h
  simp_rw [hs] at h
  rw [Finset.sum_add_distrib] at h
  rw [Fin.sum_univ_succ G]
  exact add_left_cancel (a := ∑ s : Fin k, F s.castSucc) (by rw [h]; abel)

def carried (spec : TemplateSpec) (a b : ℝ)
    (c : Fin (S m)) (s : Fin (tail m + 1)) (l : Fin (M m i)) : RegPoly m i spec :=
  chainReg m i spec a b (K m + s.val) c l +
  readF m i spec a b (K m + s.val) c l + diagPiecePoly m i spec c s l

lemma carry_zero (spec : TemplateSpec) (a b : ℝ)
    (c : Fin (S m)) (l : Fin (M m i)) :
    carried spec a b c 0 l = piece m i spec a b c 0 l := by
  rw [carried,piece,headPart,Fin.val_zero,ite_eq_left rfl];rfl

lemma carry_last (h : Setup m i) (spec : TemplateSpec) (a b : ℝ)
    (c : Fin (S m)) (l : Fin (M m i)) :
    carried spec a b c (Fin.last (tail m)) l = finalSide m i spec a b c l := by
  unfold carried
  rw [Fin.val_last,K_stop h,readF,dite_eq_right (lt_irrefl _)]
  rfl

lemma carry_step (h : Setup m i) (a b : ℝ) (c : Fin (S m))
    (l : Fin (M m i)) (s : Fin (tail m)) {v : Ctrl m i spec} (hv : v .eps = 0) :
    tangent (carried spec a b c s.succ l) v =
      X ^ jumpGamma m i c s * tangent (carried spec a b c s.castSucc l) v +
      tangent (piece m i spec a b c s.succ l) v := by
  rw [carried,carried,piece]
  simp only [tangent_add,Fin.val_succ,Fin.val_castSucc]
  rw [← Nat.add_assoc (K m) s.val 1,short_step h c l s hv,tangent_add]
  ring

lemma final_telescope (h : Setup m i) (a b : ℝ)
    (c : Fin (S m)) (l : Fin (M m i)) {v : Ctrl m i spec} (hv : v .eps = 0) :
    X ^ zStart m i c (Fin.last (tail m)) l.val * tangent (finalSide m i spec a b c l) v =
      ∑ s, X ^ zStart m i c s l.val * tangent (piece m i spec a b c s l) v := by
  rw [← carry_last h]
  refine weighted_telescoping
    (fun s => X ^ zStart m i c s l.val * tangent (carried spec a b c s l) v)
    (fun s => X ^ zStart m i c s l.val * tangent (piece m i spec a b c s l) v) ?_ ?_
  · rw [carry_zero]
  · intro s
    rw [carry_step h a b c l s hv,mul_add,← mul_assoc,← pow_add,zStart_add_jumpGamma h]

lemma scaled_telescope (h : Setup m i) (cert : TemplateCert i) (η a b : ℝ)
    (c : Fin (S m)) (l : Fin (M m i)) {v : Ctrl m i cert.spec} (hv : v .eps = 0) :
    C (η ^ (R m i - zStart m i c 0 l.val)) *
      X ^ zStart m i c (Fin.last (tail m)) l.val *
      tangent (finalSide m i cert.spec a b c l) (scaled η v) =
    ∑ s, C (η ^ (R m i - zStart m i c s l.val)) *
      X ^ zStart m i c s l.val * tangent (piece m i cert.spec a b c s l) v := by
  rw [mul_assoc,final_telescope h a b c l (show scaled η v .eps = 0 from hv),Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [scaled_piece h η a b cert,← factor_law h η c l s,map_mul]
  ring

def response (a b : ℝ) (v : Ctrl m i spec) (u : Owner m i) :=
  tangent (raw m i spec a b u.1 u.2) v

def gapPart (v : Ctrl m i spec) (y : Fin (rows m)) (l : Fin (M m i)) : ℝ[X] :=
  X ^ (free m i + H m i * y.val + l.val * rowLength m i + rowTotalLoad m i y) *
    ∑ d : Fin (rowLength m i - rowTotalLoad m i y),
      C (v (.gap y l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩)) * X ^ d.val

def topPart (v : Ctrl m i spec) : ℝ[X] :=
  X ^ (free m i + rows m * H m i) *
    ∑ d : Fin (R m i + 1 - (free m i + rows m * H m i)),
      C (v (.top ⟨free m i + rows m * H m i + d.val, by omega⟩)) * X ^ d.val

lemma gapPart_zero (v : Ctrl m i spec) (hv : ∀ y l j, v (.gap y l j) = 0)
    (y : Fin (rows m)) (l : Fin (M m i)) : gapPart v y l = 0 := by
  simp [gapPart,hv]

lemma topPart_zero (v : Ctrl m i spec) (hv : ∀ j, v (.top j) = 0) : topPart v = 0 := by
  simp [topPart,hv]

lemma splitOwner (G : Owner m i → ℝ[X]) :
    (∑ u, G u) = (∑ c, ∑ l, ∑ t, G (l,.inl (c,t))) + ∑ l, ∑ c, G (l,.inr c) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun l c => ∑ t, G (l,.inl (c,t)))]

private lemma drop_zero (x y : ℝ[X]) {s t : ℝ[X]} (hs : s = 0) (ht : t = 0) :
    x + y + s + t = x + y := by rw [hs,ht,add_zero,add_zero]

set_option maxHeartbeats 500000 in
lemma program_assembled (h : Setup m i) (cert : TemplateCert i) {η a b : ℝ}
    (p : CircuitData m i cert.spec a b η) (v : Ctrl m i cert.spec) (hv : v ∈ clean m i cert.spec) :
    tangent p.poly (scaled η v) =
      assemble (R m i) (startPos m i) η (response a b v) := by
  have hs := scaled_clean η hv
  have hg : (∑ y, ∑ l, gapPart (scaled η v) y l) = 0 := by
    simp only [gapPart_zero _ hs.2.1,Finset.sum_const_zero]
  have ht := topPart_zero (scaled η v) hs.2.2
  let G := fun u : Owner m i => C (η ^ (R m i - startPos m i u)) *
    X ^ startPos m i u * response a b v u
  have ha : ∀ (c : Fin (S m)) (l : Fin (M m i)),
      C (η ^ (R m i - zStart m i c 0 l.val)) *
        X ^ zStart m i c (Fin.last (tail m)) l.val *
        tangent (finalSide m i cert.spec a b c l) (scaled η v) =
          ∑ t, G (l,.inl (c,t)) :=
    fun c l => scaled_telescope h cert η a b c l hv.1
  have hf : ∀ (l : Fin (M m i)) (c : Fin (S m)),
      C (η ^ (R m i - (l.val * (S m * U m i) + c.val * U m i))) *
        X ^ (l.val * (S m * U m i) + c.val * U m i) *
          tangent (freeSide m i cert.spec a b c l) (scaled η v) = G (l,.inr c) :=
    fun l c => congrArg (fun p => C (η ^ (R m i - (l.val * (S m * U m i) + c.val * U m i))) *
      X ^ (l.val * (S m * U m i) + c.val * U m i) * p) (scaled_free η a b v c l)
  refine (p.poly_tan _ hs.1).trans ?_
  refine (drop_zero _ _ hg ht).trans ?_
  refine Eq.trans ?_ (splitOwner G).symm
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ha c l)
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => hf l c)

lemma occupied_surj (h : Setup m i) (cert : TemplateCert i) :
    ∃ a b η : ℝ, η ≠ 0 ∧
    ∀ p : CircuitData m i cert.spec a b η,
      ∀ y : ℕ → ℝ, ∃ v : Ctrl m i cert.spec, v .eps = 0 ∧
        ∀ s : Slot (ownerWidth m i),
          (tangent p.poly v).coeff (position (startPos m i) (ownerWidth m i) s) =
            y (position (startPos m i) (ownerWidth m i) s) := by
  obtain ⟨a,b,hab⟩ := all_raw_surj h cert
  let V := ↥(clean m i cert.spec)
  let B := fun v : V => response a b v.val
  have hsep : ∀ y : Slot (ownerWidth m i) → ℝ, ∃ v : V, ∀ s : Slot (ownerWidth m i),
      (B v s.1).coeff s.2.val = y s := by
    intro y
    let Y := fun u d => if hd : d < ownerWidth m i u then y ⟨u,⟨d,hd⟩⟩ else 0
    obtain ⟨v,hv,he⟩ := hab Y
    exact ⟨⟨v,hv⟩,fun s => (he s.1.1 s.1.2 _ s.2.isLt).trans (dite_eq_left s.2.isLt)⟩
  obtain ⟨η,hη,hcover⟩ := separate_rank (owner_disjoint h)
    (fun u => width_pos h u.2) (owner_cap h) B hsep
  refine ⟨a,b,η,hη,fun p y => ?_⟩
  obtain ⟨v,c,hcombo⟩ := hcover (fun s => y (position (startPos m i) (ownerWidth m i) s))
  refine ⟨∑ s, c s • scaled η (v s).val,?_,fun s => ?_⟩
  · have he : ∀ s, (scaled η (v s).val) .eps = 0 := fun s => (v s).property.1
    simp [Finset.sum_apply,he]
  · rw [tangent_sum_dir,finsetSum_coeff]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hcombo s)
    rw [tangent_smul_dir,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,
      program_assembled h cert p _ (v j).property]

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
