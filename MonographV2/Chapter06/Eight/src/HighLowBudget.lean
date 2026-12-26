import ForcedHighColumns
/-! BELLMAN low columns: keep only monic-input coordinates above the cut;
below it pay once for the actual normalized new output column. -/
namespace MF25.ChapterSix.LowColumns
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.ForcedHigh
open scoped Polynomial
noncomputable section
variable {s : Finset ℝ} {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {p q : ℝ[X]}
variable {a b j t z : ℕ}
theorem above_cut {cut : ℕ} (h : GateRows V D e) (hr : Recorded s D e)
    (hp : GateInput V p) (hq : GateInput V q) (ha : p.natDegree=a) (hb : q.natDegree=b)
    (hz : (rowRemainder D e (p*q)).natDegree ≤ z)
    (hl : ∀ i ∈ keepLeft D a b z, cut ≤ i+b → p.coeff i ∈ scalars s)
    (hr' : ∀ j ∈ keepRight D a b z, cut ≤ a+j → q.coeff j ∈ scalars s) :
    (∀ i, cut ≤ i+b → p.coeff i ∈ scalars s) ∧ (∀ j, cut ≤ a+j → q.coeff j ∈ scalars s) := by
  let S (t : ℕ) := (∀ i, i+b=t → p.coeff i ∈ scalars s) ∧
      (∀ j, a+j=t → q.coeff j ∈ scalars s)
  suffices all : ∀ t, cut ≤ t → S t from ⟨fun i hu => (all (i+b) hu).1 i rfl, fun j hu => (all (a+j) hu).2 j rfl⟩
  have oneStep (t : ℕ) (hct : cut ≤ t) (ih : ∀ u, t<u → S u) : S t := by
    have LP (i : ℕ) (hi : t < i+b) := (ih _ hi).1 i rfl
    have RQ (j : ℕ) (hj : t < a+j) := (ih _ hj).2 j rfl
    have L (hc : ¬forced D z t ∨ hasRight D a b t) (i : ℕ) (hi : i+b=t) :
        p.coeff i ∈ scalars s := by
      apply coord_of_low h hr hp ha (fun hli => hl _ (Finset.mem_filter.mpr ⟨hli,hi ▸ hc⟩) (by omega))
      exact fun d _ hh => LP d (by omega)
    have R (hc : ¬(forced D z t ∧ hasRight D a b t)) (j : ℕ) (hj : a+j=t) :
        q.coeff j ∈ scalars s := by
      apply coord_of_low h hr hq hb
      · intro hli
        apply hr' _ (Finset.mem_filter.mpr ⟨hli,?_⟩) (by omega)
        exact fun hf => hc ⟨hj ▸ hf, j, hli, hj⟩
      exact fun d _ hh => RQ d (by omega)
    by_cases hf : forced D z t
    · have hc := missing_row h hr hf.2 (hz.trans_lt hf.1) ha hb LP RQ
      by_cases hh : hasRight D a b t
      · have hl₀ := L (Or.inr hh)
        refine ⟨hl₀,fun j hj => recover_right hp.monic ha hb hj hc ?_ RQ⟩
        intro i ht
        rcases ht.eq_or_lt with he|he
        · exact hl₀ i he.symm
        exact LP i he
      have hr₀ := R (by tauto)
      refine ⟨fun i hi => recover_right hq.monic hb ha (by omega : b+i=t) ?_ ?_ ?_, hr₀⟩
      · rwa [mul_comm]
      · intro j ht
        rcases ht.eq_or_lt with he|he
        · exact hr₀ j (by omega)
        exact RQ j (by omega)
      exact fun j ht => LP j (by omega)
    exact ⟨L (Or.inl hf), R (by tauto)⟩
  intro t hct
  generalize hK : a+b-t = K
  induction K using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    apply oneStep _ hct
    intro u hu
    by_cases htu : a+b < u
    · constructor
      · intro i hi; rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
        exact (scalars _).zero_mem
      intro j hj; rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j)]
      exact (scalars _).zero_mem
    apply ih (a+b-u) (by omega) u (by omega) rfl

def upperL (D : Finset ℕ) (a b z u : ℕ) :=
  (keepLeft D a b z).filter (fun i => u < i+b)
def upperR (D : Finset ℕ) (a b z u : ℕ) :=
  (keepRight D a b z).filter (fun j => u < a+j)
def newLow (D : Finset ℕ) (u : ℕ) := Finset.range (u+1) \ D
def cutFee (D : Finset ℕ) (a b z u : ℕ) :=
  (upperL D a b z u).card + (upperR D a b z u).card + (newLow D u).card

theorem high_projection {v : ℕ} {w : ℝ[X]} (h : GateRows V D e) (hr : Recorded s D e)
    (hh : ∀ i, v ≤ i → w.coeff i ∈ scalars s) :
    (rowProjection D e w).coeff v ∈ scalars s := by
  rw [rowProjection,←lcoeff_apply,map_sum]; apply (scalars s).sum_mem
  intro i hi
  rw [lcoeff_apply,coeff_C_mul]
  rcases le_or_gt v i with hn|hn
  · exact (scalars s).mul_mem (hh i hn) (hr i hi v)
  rw [coeff_eq_zero_of_natDegree_lt ((h.bound i hi).trans_lt hn),mul_zero]
  exact (scalars s).zero_mem

theorem cut_column {u : ℕ} (h : GateRows V D e) (hr : Recorded s D e)
    (hp : GateInput V p) (hq : GateInput V q) (ha : p.natDegree=a) (hb : q.natDegree=b)
    (hz : (rowRemainder D e (p*q)).natDegree=z) (hu : u<z) :
    ∃ t : Finset ℝ, s⊆t ∧ Known t (reducedColumn D e (p*q)) ∧ t.card ≤ s.card + cutFee D a b z u := by
  let w := reducedColumn D e (p*q)
  let s₁ := recordRows s (upperL D a b z u) p
  let s₂ := recordRows s₁ (upperR D a b z u) q
  let s₃ := recordRows s₂ (newLow D u) w
  have h₁ : s⊆s₁ := incl_record ..
  have h₂ : s₁⊆s₂ := incl_record ..
  have h₃ : s₂⊆s₃ := incl_record ..
  have hr₃ := hr.mono (h₁.trans (h₂.trans h₃))
  obtain ⟨hP,hQ⟩ := above_cut (cut:=u+1) h hr₃ hp hq ha hb hz.le
    (fun i hi hc => scalars_mono (h₂.trans h₃) (record_known s p (show i ∈ upperL D a b z u from
      Finset.mem_filter.mpr ⟨hi,hc⟩)))
    (fun j hj hc => scalars_mono h₃ (record_known s₁ q (show j ∈ upperR D a b z u from
      Finset.mem_filter.mpr ⟨hj,hc⟩)))
  have prodAbove (j : ℕ) (hj : u<j) := product_above ha hb hP hQ hj
  have remAbove (j : ℕ) (hj : u<j) : (rowRemainder D e (p*q)).coeff j ∈ scalars s₃ := by
    rw [rowRemainder,coeff_sub]
    exact (scalars _).sub_mem (prodAbove j hj)
      (high_projection h hr₃ (fun i hi => prodAbove i (hj.trans_le hi)))
  refine ⟨s₃,h₁.trans (h₂.trans h₃),?_,?_⟩
  · intro j
    rcases lt_or_ge u j with hj|hj
    · rw [reducedColumn,monicAt,coeff_C_mul,hz]
      exact (scalars _).mul_mem ((scalars _).inv_mem (remAbove z hu)) (remAbove j hj)
    by_cases hD : j∈D
    · rw [reducedColumn,monicAt,coeff_C_mul,h.rem_zero _ hD,mul_zero]
      exact (scalars _).zero_mem
    exact record_known s₂ w (show j ∈ newLow D u from
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),hD⟩)
  have b₁ : s₁.card ≤ _ := record_size s (upperL D a b z u) p
  have b₂ : s₂.card ≤ _ := record_size s₁ (upperR D a b z u) q
  have b₃ : s₃.card ≤ _ := record_size s₂ (newLow D u) w
  unfold cutFee
  omega

def best (D : Finset ℕ) (a b z : ℕ) : ℕ → ℕ
  | 0 => ForcedHigh.price D a b z
  | u+1 => min (cutFee D a b z u) (best D a b z u)

def lowSpent : GateWord → ℕ
  | [] => 0
  | (a,b,z)::l => lowSpent l + best (gatePivots l) a b z z

theorem sharpen_all {l : GateWord} (h : GateHistory l V) :
    Funded V (gatePivots l) (lowSpent l) := by
  induction h with
  | start => exact funded_start
  | @push l V p q a b z prev hp hq ha hb hn hm pay ih =>
    obtain ⟨e,s,hg,hr,hk⟩ := ih
    obtain ⟨e',_,hg',_,_⟩ := pay
    have hrmem : rowRemainder (gatePivots l) e (p*q) ∈ augment V (p*q) :=
      (augment V (p*q)).sub_mem (new_mem V (p*q)) (old_mem (hg.proj_mem _))
    obtain ⟨hnz,hnd⟩ := hg.enter hn
    have hz := (Finset.mem_insert.mp (hg'.shape _ hrmem hnz)).resolve_right hnd
    obtain ⟨hw,hd,he,_,hs⟩ := hg.new_column hn
    rw [hz] at hs hd
    suffices all : ∀ u≤z, Funded (augment V (p*q)) (insert z (gatePivots l))
        (lowSpent l + best (gatePivots l) a b z u) from all z le_rfl
    intro u; induction u with
    | zero =>
      intro _
      rw [best,ForcedHigh.price,min_def];split
      · obtain ⟨t,ht,hf,hc'⟩ := charged_product hg hr hp hq ha hb hz.le
        have hi := hr.mono ht
        exact ⟨_,t,hs,hi.with_column (hi.pay_product hf) z,by omega⟩
      subst a;subst b
      have hh := hr.pay_rows hg prev.program (show SameRow V p.natDegree p from ⟨hp.mem,hp.monic,rfl⟩)
        (show SameRow V q.natDegree q from ⟨hq.mem,hq.monic,rfl⟩) rfl hw hd he
      exact ⟨_,_,hs,(hr.mono (incl_record ..)).with_column hh z,
        (record_size ..).trans (Nat.add_le_add_right hk _)⟩
    | succ u ih =>
      intro hu
      rw [best,min_def];split
      · obtain ⟨t,ht,hc,hb'⟩ := cut_column hg hr hp hq ha hb hz (by omega : u<z)
        exact ⟨_,t,hs,(hr.mono ht).with_column hc z,by omega⟩
      exact ih (by omega)

theorem exact56_bound_all {l : GateWord} (h : GateHistory l V) (hp : p ∈ V)
    (hd : p.natDegree=56) (hi : AlgebraicIndependent ℚ (fun j : Fin 57 => p.coeff j.val)) :
    57≤lowSpent l+((gatePivots l).filter (fun j => j≤56)).card :=
  (RealHistory.actual_end_test (sharpen_all h) hp hd (by decide) hi).2

#print axioms above_cut
#print axioms cut_column
#print axioms sharpen_all
#print axioms exact56_bound_all
end
end MF25.ChapterSix.LowColumns
