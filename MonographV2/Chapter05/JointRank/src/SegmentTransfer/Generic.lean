import SegmentTransfer.Parameter
import SegmentTransfer.Initial

/-! One real choice of the two fixed parameters works for all ordered
off-diagonal pairs. Diagonal controls are set first. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

abbrev CopyRows (r : Fin (M m i)) :=
  {s : Slot (width m i) // s.2.val % M m i = r.val}

def CoversPair (spec : TemplateSpec) (a b : ℝ) (l r : Fin (M m i)) : Prop :=
  ∀ y : Side m → ℕ → ℝ, ∃ v ∈ pairSpace spec l r, ∀ (s : Side m) (d : ℕ),
    d < width m i s → d % M m i = r.val →
    (tangent (raw m i spec a b l s) v).coeff d = y s d

lemma pair_polynomial (h : Setup m i) (cert : TemplateCert i)
    (l r : Fin (M m i)) (hne : l ≠ r) :
    ∃ P : MvPolynomial (Fin 2) ℝ, (∃ a, MvPolynomial.eval a P ≠ 0) ∧
      ∀ x, MvPolynomial.eval x P ≠ 0 → CoversPair cert.spec (x 0) (x 1) l r := by
  classical
  obtain ⟨a,b,hr,hl⟩ := exists_ab_theta_one_zero (Fin.val_ne_of_ne hne.symm)
  let z : AB := ![a,b]
  let p := fun (x : AB) (s : CopyRows r) => raw m i cert.spec (x 0) (x 1) l s.val.1
  let d := fun s : CopyRows r => s.val.2.val
  have hmain : ∀ y : CopyRows r → ℝ, ∃ v ∈ pairSpace cert.spec l r,
      ∀ j, (tangent (p z j) v).coeff (d j) = y j := by
    intro y
    let y' := fun s t =>
      if ht : t < width m i s ∧ t % M m i = r.val then
        y ⟨⟨s,⟨t,ht.1⟩⟩,ht.2⟩ else 0
    obtain ⟨v,hv,he⟩ := pair_surj h cert hl hr y'
    refine ⟨v,hv,fun j => ?_⟩
    exact (he j.val.1 _ j.val.2.isLt j.property).trans
      (dite_eq_left ⟨j.val.2.isLt,j.property⟩)
  obtain ⟨P,hP,hgen⟩ := generic_surjection p d (fun j => dep_raw _ _ _ _ _) _ z hmain
  refine ⟨P,⟨z,hP⟩,fun x hx y => ?_⟩
  obtain ⟨v,hv,he⟩ := hgen x hx (fun s => y s.val.1 s.val.2.val)
  exact ⟨v,hv,fun s t ht hm => he ⟨⟨s,⟨t,ht⟩⟩,hm⟩⟩

lemma common_pairs (h : Setup m i) (cert : TemplateCert i) :
    ∃ a b : ℝ, ∀ l r : Fin (M m i), l ≠ r → CoversPair cert.spec a b l r := by
  classical
  let pairs := {p : Fin (M m i) × Fin (M m i) // p.1 ≠ p.2}
  choose P hp hgen using fun p : pairs => pair_polynomial h cert p.val.1 p.val.2 p.property
  obtain ⟨x,hx⟩ := exists_common_ab P hp
  exact ⟨x 0,x 1,fun l r hne => hgen ⟨(l,r),hne⟩ x (hx _)⟩

def clean (m : ℕ) (i : Fin 8) (spec : TemplateSpec) : Submodule ℝ (Ctrl m i spec) where
  carrier := {v | v .eps = 0 ∧ (∀ y l j, v (.gap y l j) = 0) ∧ ∀ j, v (.top j) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv,hg,ht⟩ ⟨hw,hg',ht'⟩
    simp [hv,hw,hg,hg',ht,ht']
  smul_mem' := by
    rintro a v ⟨hv,hg,ht⟩
    simp [hv,hg,ht]

lemma pair_clean {l r : Fin (M m i)} {v : Ctrl m i spec} (hv : v ∈ pairSpace spec l r) :
    v ∈ clean m i spec :=
  ⟨pair_eps hv,fun _ _ _ => null_param hv _ id,fun _ => null_param hv _ id⟩

def diagCtrl (spec : TemplateSpec) (y : Owner m i → ℕ → ℝ) : Ctrl m i spec
  | .diagPiece c s l j => y (l,.inl (c,s)) (l.val+j.val*M m i)
  | .diagFree c l j => y (l,.inr c) (l.val+j.val*M m i)
  | _ => 0

lemma diag_clean (spec : TemplateSpec) (y : Owner m i → ℕ → ℝ) :
    diagCtrl spec y ∈ clean m i spec := ⟨rfl,fun _ _ _ => rfl,fun _ => rfl⟩

lemma diag_readF (spec : TemplateSpec) (a b : ℝ) (y : Owner m i → ℕ → ℝ)
    (k : ℕ) (c : Fin (S m)) (l : Fin (M m i)) :
    tangent (readF m i spec a b k c l) (diagCtrl spec y) = 0 := by
  unfold readF tmRead
  split_ifs
  · rw [tan_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [tan_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [tan_sum]
    exact Finset.sum_eq_zero fun t _ => tangent_smul_X_eq_zero _ rfl
  · rw [tan_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs
    · exact tangent_smul_X_eq_zero _ rfl
    · exact tan_zero _
  · rw [tan_sum]
    exact Finset.sum_eq_zero fun t _ => tangent_smul_X_eq_zero _ rfl

lemma diag_readG (spec : TemplateSpec) (a b : ℝ) (y : Owner m i → ℕ → ℝ)
    (k : ℕ) (c : Fin (S m)) (l : Fin (M m i)) :
    tangent (readG m i spec a b k c l) (diagCtrl spec y) = 0 := by
  unfold readG
  split_ifs
  · rw [tan_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs
    · exact tangent_smul_X_eq_zero _ rfl
    · exact tan_zero _
  · exact tan_zero _

lemma diag_head (cert : TemplateCert i) (a b : ℝ) (y : Owner m i → ℕ → ℝ)
    (c : Fin (S m)) (s : Fin (tail m + 1)) (l : Fin (M m i)) :
    tangent (headPart m i cert.spec a b c s l) (diagCtrl cert.spec y) = 0 := by
  unfold headPart
  split
  · exact tangent_chainReg_zero_of_lt cert.wf (v := diagCtrl cert.spec y)
      rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (K m) (Nat.sub_le _ _) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun s hs => by unfold K at hs; omega) c l
  · dsimp only
    rw [tan_fixed,diag_readG,mul_zero]

lemma diag_hits (h : Setup m i) (cert : TemplateCert i) (a b : ℝ) (y : Owner m i → ℕ → ℝ)
    (l : Fin (M m i)) (s : Side m) (d : ℕ) (hd : d < width m i s)
    (hr : d % M m i = l.val) :
    (tangent (raw m i cert.spec a b l s) (diagCtrl cert.spec y)).coeff d = y (l,s) d := by
  have he : l.val + d / M m i * M m i = d := by
    rw [← hr,mul_comm (d / M m i),Nat.mod_add_div]
  rcases s with ⟨c,t⟩|c
  · rw [raw,piece,tangent_add,tangent_add,diag_head,diag_readF,zero_add,zero_add,
      coeff_tangent_diagPiecePoly (M_pos h) c t (width_le_W h c t) l _ d hd]
    exact congrArg (y (l,.inl (c,t))) he
  · rw [raw,freeSide,tangent_add,tan_sum]
    have hz : (∑ reg : Fin (U m i),
        tangent ((MvPolynomial.X (ParamIdx.freeRead c l reg) : Param (ParamIdx m i cert.spec)) •
          allReg m i cert.spec a b reg.val) (diagCtrl cert.spec y)) = 0 :=
      Finset.sum_eq_zero fun _ _ => tangent_smul_X_eq_zero _ rfl
    rw [hz,zero_add,coeff_tangent_diagFree (M_pos h) c l _ d hd]
    exact congrArg (y (l,.inr c)) he

lemma all_raw_surj (h : Setup m i) (cert : TemplateCert i) :
    ∃ a b : ℝ, ∀ y : Owner m i → ℕ → ℝ, ∃ v ∈ clean m i cert.spec,
      ∀ (l : Fin (M m i)) (s : Side m) (d : ℕ), d < width m i s →
        (tangent (raw m i cert.spec a b l s) v).coeff d = y (l,s) d := by
  obtain ⟨a,b,hall⟩ := common_pairs h cert
  refine ⟨a,b,fun y => ?_⟩
  let u := diagCtrl cert.spec y
  let Y := fun l s d => y (l,s) d - (tangent (raw m i cert.spec a b l s) u).coeff d
  have hpair : ∀ l r : Fin (M m i), ∃ v ∈ pairSpace cert.spec l r, ∀ s d,
      d < width m i s → d % M m i = r.val →
      (tangent (raw m i cert.spec a b l s) v).coeff d = Y l s d := by
    intro l r
    by_cases he : l = r
    · subst r
      refine ⟨0,Submodule.zero_mem _,fun s d hd hm => ?_⟩
      unfold Y u
      rw [tangent_zero_dir,coeff_zero,diag_hits h cert a b y l s d hd hm,sub_self]
    exact hall l r he (Y l)
  choose v hv he using hpair
  let V := ∑ l, ∑ r, v l r
  have hV : V ∈ clean m i cert.spec :=
    Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun r _ => pair_clean (hv l r)
  refine ⟨u+V, Submodule.add_mem _ (diag_clean _ _) hV,fun l s d hd => ?_⟩
  let r : Fin (M m i) := ⟨d % M m i,Nat.mod_lt _ (M_pos h)⟩
  have hVV : (tangent (raw m i cert.spec a b l s) V).coeff d = Y l s d := by
    unfold V
    rw [tangent_sum_dir,finsetSum_coeff,Finset.sum_eq_single l]
    · rw [tangent_sum_dir,finsetSum_coeff,Finset.sum_eq_single r]
      · exact he l r s d hd rfl
      · intro q _ hq
        exact (sparse_raw h a b (hv l q) l s).coeff_zero
          (fun heq => hq (Fin.ext heq.symm))
      · simp
    · intro p _ hp
      rw [tangent_sum_dir,finsetSum_coeff]
      exact Finset.sum_eq_zero fun q _ => by
        rw [(sparse_raw h a b (hv p q) l s).inactive (Ne.symm hp),coeff_zero]
    · simp
  rw [tangent_add_dir,coeff_add,hVV]
  unfold Y
  ring

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
