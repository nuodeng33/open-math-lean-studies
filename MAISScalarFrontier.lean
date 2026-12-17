module

public import MAISScalarCriterion

@[expose] public section

/-! Proposition 9. The actual recovered tied frontiers in one dimension. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.AlignmentFrontier.Tied.Recovery
noncomputable section
variable {m d : ℕ} {w : Fin m → ℝ} {s α ε c : ℝ}

def Coherent (w : Fin m → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ i j, i ≠ j → w i ≠ 0 → w j ≠ 0 → |w i*w j| / (|w i| * |w j|) ≤ c

def Qrec (m d : ℕ) (s α ε : ℝ) : ℝ :=
  sInf {a | ∃ (W : Mat m 1) (b : Fin m → ℝ),
    Sparse W ∧ Recovers (W 0) d s α ε ∧ loss s W b = a}

def Prec (m d : ℕ) (s α ε c : ℝ) : ℝ :=
  sInf {a | ∃ (W : Mat m 1) (b : Fin m → ℝ),
    Coherent (W 0) c ∧ Recovers (W 0) d s α ε ∧ loss s W b = a}

theorem mono_column (hc : c < 1) (hw : Coherent w c)
    {i j : Fin m} (hi : w i ≠ 0) (hj : w j ≠ 0) : i = j := by
  by_contra hn
  have hh := hw.2 i j hn hi hj
  rw [← abs_mul,div_self (abs_ne_zero.mpr (mul_ne_zero hi hj))] at hh
  exact hc.not_ge hh

theorem frontiers_equal (m d : ℕ) (hs : 0 < s) (hs' : s < 1)
    (ha : 0 < α) (hc : 0 ≤ c) (hp : c = 1 ∨ d = 1) (ε : ℝ) :
    Qrec m d s α ε = Prec m d s α ε c := by
  unfold Qrec Prec
  congr 1
  ext t
  constructor
  · rintro ⟨W,b,_,hr,hb⟩
    refine ⟨W,b,⟨hc,?_⟩,hr,hb⟩
    intro i j hij hi hj
    rcases hp with rfl | rfl
    · rw [← abs_mul,div_self (abs_ne_zero.mpr (mul_ne_zero hi hj))]
    · obtain ⟨D,hD,_⟩ := active_dictionary (W 0) 1 hs hs' ha
      obtain ⟨f,_⟩ := hr D hD
      exact (hij (congrArg Subtype.val (f.injective
        (show f ⟨i,hi⟩ = f ⟨j,hj⟩ from Subsingleton.elim _ _)))).elim
  · rintro ⟨W,b,_,hr,hb⟩
    exact ⟨W,b,fun _ _ _ _ _ => Subsingleton.elim _ _,hr,hb⟩

theorem silent_loss (hs : 0 < s) (hs' : s < 1) (W : Mat m 1)
    (b : Fin m → ℝ) (j : Fin m) (hj : W 0 j = 0) :
    risk s W b j = variance s + (relu (b j) - (1-s)/2)^2 := by
  simp only [risk,err,output,Fin.sum_univ_one,hj,zero_mul,zero_add]
  rw [marginal_integral hs.le hs'.le j (f:= fun x => (x-relu (b j))^2) (by fun_prop),
    integral_constant_prediction hs.le hs'.le]

theorem mono_lower (hm : 2 ≤ m) (hs : 0 < s) (hs' : s < 1) (hc : c < 1)
    (W : Mat m 1) (b : Fin m → ℝ) (hw : Coherent (W 0) c) :
    ((m-1:ℕ):ℝ)*variance s ≤ loss s W b := by
  obtain ⟨i,hi⟩ : ∃ i : Fin m, ∀ j, j ≠ i → W 0 j = 0 := by
    by_cases h : ∃ i, W 0 i ≠ 0
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun j hn => Classical.byContradiction fun hj => hn (mono_column hc hw hj hi)⟩
    · push_neg at h
      exact ⟨⟨0,by omega⟩,fun j _ => h j⟩
  rw [loss_eq_sum hs.le hs'.le,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  calc
    _ = ∑ _j ∈ Finset.univ.erase i, variance s := by
      simp [Finset.sum_const,Finset.card_erase_of_mem,nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.univ.erase i, risk s W b j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [silent_loss hs hs' _ _ _ (hi j (Finset.mem_erase.mp hj).1)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ := le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

def unitW (i : Fin m) : Mat m 1 := fun _ j => if j=i then 1 else 0

def unitB (i : Fin m) (s : ℝ) := fun j => if j=i then 0 else (1-s)/2

theorem mono_exact (hs : 0 < s) (hs' : s < 1) (i : Fin m) :
    loss s (unitW i) (unitB i s) = ((m-1:ℕ):ℝ)*variance s := by
  have hi : risk s (unitW i) (unitB i s) i = 0 := by
    unfold risk
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [inputLaw_ae_unit m hs.le hs'.le] with x hx
    have he : mid (unitW i) x 0 = x i := by simp [mid,unitW,ite_mul]
    have hx' : 0 ≤ x i := hx.1 i
    simp [err,output,he,unitW,unitB,relu,hx']
  rw [loss_eq_sum hs.le hs'.le,← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi,zero_add]
  calc
    _ = ∑ _j ∈ Finset.univ.erase i, variance s := by
      apply Finset.sum_congr rfl
      intro j hj
      have hn := (Finset.mem_erase.mp hj).1
      rw [silent_loss hs hs' _ _ _ (by simp [unitW,hn])]
      simp [unitB,hn,relu,le_of_lt (half_pos (sub_pos.mpr hs'))]
    _ = _ := by simp [Finset.sum_const,Finset.card_erase_of_mem,nsmul_eq_mul]

theorem recovered_placement (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    (he : 0 ≤ ε) (he' : ε < 1) (hd : 2 ≤ d)
    (place : Bool → Fin m)
    (hp : ∀ σ i, 0 < sign σ*w i → i = place σ ∧ α/2 < sign σ*w i) :
    Recovers w d s α ε := by
  apply (scalar_criterion w d hs hs' ha he he').mpr
  refine ⟨fun σ i j hi hj => (hp σ i hi).1.trans (hp σ j hj).1.symm,?_,?_⟩
  · have hb : Fintype.card (signs w) ≤ Fintype.card Bool :=
      Fintype.card_le_of_injective (fun i : signs w => (i:Bool)) Subtype.val_injective
    exact hb.trans (show Fintype.card Bool ≤ d by simpa using hd)
  · rintro σ ⟨i,hi⟩
    apply (hp σ i hi).2.trans_le
    refine (le_max_right 0 _).trans ?_
    exact Finset.single_le_sum (f:=fun i => relu (sign σ*w i))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ i)

theorem mono_attain (hm : 2 ≤ m) (hd : 2 ≤ d)
    (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (ha' : α ≤ Real.sqrt 2)
    (he : 0 ≤ ε) (he' : ε < 1) (hc : 0 ≤ c) (hc' : c < 1) :
    Prec m d s α ε c = ((m-1:ℕ):ℝ)*variance s := by
  let i : Fin m := ⟨0,by omega⟩
  have hi : ∀ j, unitW i 0 j ≠ 0 → j=i := by simp [unitW]
  have hw : Coherent (unitW i 0) c :=
    ⟨hc,fun j k h hj hk => (h ((hi j hj).trans (hi k hk).symm)).elim⟩
  have hr : Recovers (unitW i 0) d s α ε := by
    apply recovered_placement hs hs' ha he he' hd (fun _ => i)
    intro σ j hj
    have H := hi j (right_ne_zero_of_mul hj.ne')
    subst j
    refine ⟨rfl,?_⟩
    cases σ <;> simp [sign,unitW] at hj ⊢ <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold Prec
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨unitW i,unitB i s,hw,hr,mono_exact hs hs' i⟩
  · rintro _ ⟨W,b,hW,_,rfl⟩
    exact mono_lower hm hs hs' hc' W b hW

#print axioms frontiers_equal
#print axioms mono_attain

end
end MAIS.AlignmentFrontier.Tied.Recovery
