import OriginalHistory56
/-! EIGHT-FLAGS: the BELLMAN forced high row discount applies to every step
of the actual polynomial circuit. The two monic inputs share at most one pivot
coordinate for each forbidden higher output row, counted once in their union. -/
namespace MF25.ChapterSix.ForcedHigh
open Polynomial StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
variable {s : Finset ℝ} {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {p q : ℝ[X]}
variable {a b j t z : ℕ}
theorem projection_known (h : GateRows V D e) (hr : Recorded s D e) (hd : t ∉ D)
    (hp : ∀ d ∈ D, t < d → p.coeff d ∈ scalars s) :
    (rowProjection D e p).coeff t ∈ scalars s := by
  rw [rowProjection,←lcoeff_apply,map_sum]
  apply (scalars s).sum_mem
  intro i hi
  rw [lcoeff_apply,coeff_C_mul]
  by_cases hti : t < i
  · exact (scalars s).mul_mem (hp i hi hti) (hr i hi t)
  have hlt : i < t := lt_of_le_of_ne (Nat.le_of_not_gt hti) (fun he => hd (he ▸ hi))
  rw [coeff_eq_zero_of_natDegree_lt ((h.bound i hi).trans_lt hlt),mul_zero]
  exact (scalars s).zero_mem

theorem missing_input (h : GateRows V D e) (hr : Recorded s D e) (hp : p ∈ V)
    (ht : t ∉ D) (hk : ∀ d ∈ D, t < d → p.coeff d ∈ scalars s) :
    p.coeff t ∈ scalars s := h.reconstruct hp ▸ projection_known h hr ht hk

theorem product_above (ha : p.natDegree = a) (hb : q.natDegree=b)
    (hp : ∀ i, t < i+b → p.coeff i ∈ scalars s)
    (hq : ∀ j, t < a+j → q.coeff j ∈ scalars s)
    {d : ℕ} (hd : t<d) : (p*q).coeff d ∈ scalars s := by
  rw [coeff_mul]; apply (scalars s).sum_mem
  rintro ⟨u,v⟩ huv
  obtain hdv : u+v=d := Finset.mem_antidiagonal.mp huv
  by_cases hu : u≤a
  · by_cases hv : v≤b
    · exact (scalars s).mul_mem (hp _ (by omega)) (hq _ (by omega))
    rw [coeff_eq_zero_of_natDegree_lt (p:=q) (by omega : q.natDegree < v),mul_zero]
    exact (scalars s).zero_mem
  rw [coeff_eq_zero_of_natDegree_lt (p:=p) (by omega : p.natDegree < u),zero_mul]
  exact (scalars s).zero_mem

theorem missing_row (h : GateRows V D e) (hr : Recorded s D e) (ht : t ∉ D)
    (hz : (rowRemainder D e (p*q)).natDegree < t)
    (ha : p.natDegree = a) (hb : q.natDegree=b)
    (hp : ∀ i, t < i+b → p.coeff i ∈ scalars s)
    (hq : ∀ j, t < a+j → q.coeff j ∈ scalars s) :
    (p*q).coeff t ∈ scalars s := by
  have hz' := coeff_eq_zero_of_natDegree_lt hz
  rw [rowRemainder,coeff_sub,sub_eq_zero] at hz'
  rw [hz']; exact projection_known h hr ht (fun _ _ hn => product_above ha hb hp hq hn)

theorem recover_right (hpm : p.Monic) (ha : p.natDegree=a) (hb : q.natDegree=b)
    (hj : a+j=t)
    (hc : (p*q).coeff t ∈ scalars s)
    (hp : ∀ i, t ≤ i+b → p.coeff i ∈ scalars s)
    (hq : ∀ k, t < a+k → q.coeff k ∈ scalars s) :
    q.coeff j ∈ scalars s := by
  let A := Finset.antidiagonal t
  have hm : (a,j) ∈ A := Finset.mem_antidiagonal.mpr hj
  let f (m : ℕ × ℕ) := p.coeff m.1 * q.coeff m.2
  have hx : ∑ m ∈ A.erase (a,j), f m ∈ scalars s := by
    apply (scalars s).sum_mem
    rintro ⟨u,v⟩ hmem
    obtain ⟨hne,hA⟩ := Finset.mem_erase.mp hmem
    obtain huv : u+v=t := Finset.mem_antidiagonal.mp hA
    dsimp only [f]
    by_cases h₁ : u≤a
    · by_cases h₂ : v≤b
      · apply (scalars s).mul_mem (hp _ (by omega)) (hq _ ?_)
        by_contra! hn
        have h' : u=a := by omega
        have h'' : v=j := by omega
        exact hne (by subst u;subst v;rfl)
      rw [coeff_eq_zero_of_natDegree_lt (p:=q) (by omega : q.natDegree < v),mul_zero]
      exact (scalars s).zero_mem
    rw [coeff_eq_zero_of_natDegree_lt (p:=p) (by omega : p.natDegree < u),zero_mul]
    exact (scalars s).zero_mem
  have H := Finset.sum_erase_add A f hm
  have H' : (∑ m ∈ A.erase (a,j), f m) + q.coeff j = (p*q).coeff t := by
    simpa only [f, ←ha, hpm.coeff_natDegree, one_mul, A,coeff_mul] using H
  have hh := (scalars s).sub_mem hc hx
  rwa [←H',add_sub_cancel_left] at hh

def forced (D : Finset ℕ) (z t : ℕ) : Prop := z<t ∧ t∉D
instance (D : Finset ℕ) (z t : ℕ) : Decidable (forced D z t) := by unfold forced; infer_instance

def hasRight (D : Finset ℕ) (a b t : ℕ) : Prop := ∃ j ∈ lowInputs D b, a+j=t
instance (D : Finset ℕ) (a b t : ℕ) : Decidable (hasRight D a b t) := by
  unfold hasRight; infer_instance

def keepLeft (D : Finset ℕ) (a b z : ℕ) : Finset ℕ :=
  (lowInputs D a).filter fun i => ¬forced D z (i+b) ∨ hasRight D a b (i+b)
def keepRight (D : Finset ℕ) (a b z : ℕ) : Finset ℕ :=
  (lowInputs D b).filter fun j => ¬forced D z (a+j)

theorem coord_of_low (h : GateRows V D e) (hr : Recorded s D e) (hp : GateInput V p)
    (ha : p.natDegree=a) {i : ℕ}
    (hl : i∈lowInputs D a → p.coeff i ∈ scalars s)
    (hu : ∀ d ∈ D, i<d → p.coeff d ∈ scalars s) :
    p.coeff i ∈ scalars s := by
  by_cases hd : i∈D
  · rcases Nat.eq_zero_or_pos i with rfl|hi
    · rw [hp.vanishes]; exact (scalars _).zero_mem
    rcases lt_trichotomy i a with hlt|he|hgt
    · exact hl (Finset.mem_filter.mpr ⟨hd,hi,hlt⟩)
    · rw [he,←ha,hp.monic.coeff_natDegree]; exact (scalars _).one_mem
    rw [coeff_eq_zero_of_natDegree_lt (ha.trans_lt hgt)]; exact (scalars _).zero_mem
  exact missing_input h hr hp.mem hd hu

theorem forced_recovery (h : GateRows V D e) (hr : Recorded s D e)
    (hp : GateInput V p) (hq : GateInput V q) (ha : p.natDegree=a) (hb : q.natDegree=b)
    (hz : (rowRemainder D e (p*q)).natDegree ≤ z)
    (hl : ∀ i ∈ keepLeft D a b z, p.coeff i ∈ scalars s)
    (hr' : ∀ j ∈ keepRight D a b z, q.coeff j ∈ scalars s) :
    Known s p ∧ Known s q := by
  let S (t : ℕ) := (∀ i, i+b=t → p.coeff i ∈ scalars s) ∧
      (∀ j, a+j=t → q.coeff j ∈ scalars s)
  suffices all : ∀ t, S t from ⟨fun i => (all (i+b)).1 i rfl, fun j => (all (a+j)).2 j rfl⟩
  have oneStep (t : ℕ) (ih : ∀ u, t<u → S u) : S t := by
    have LP (i : ℕ) (hi : t < i+b) := (ih _ hi).1 i rfl
    have RQ (j : ℕ) (hj : t < a+j) := (ih _ hj).2 j rfl
    have L (hc : ¬forced D z t ∨ hasRight D a b t) (i : ℕ) (hi : i+b=t) :
        p.coeff i ∈ scalars s := by
      apply coord_of_low h hr hp ha (fun hli => hl _ (Finset.mem_filter.mpr ⟨hli,hi ▸ hc⟩))
      exact fun d _ hh => LP d (by omega)
    have R (hc : ¬(forced D z t ∧ hasRight D a b t)) (j : ℕ) (hj : a+j=t) :
        q.coeff j ∈ scalars s := by
      apply coord_of_low h hr hq hb
      · intro hli
        apply hr' _ (Finset.mem_filter.mpr ⟨hli,?_⟩)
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
  intro t
  generalize hK : a+b-t = K
  induction K using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    apply oneStep
    intro u hu
    by_cases htu : a+b < u
    · constructor
      · intro i hi; rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
        exact (scalars _).zero_mem
      intro j hj; rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j)]
      exact (scalars _).zero_mem
    apply ih (a+b-u) (by omega) u rfl

def forcedRows (D : Finset ℕ) (a b z : ℕ) :=
  (((lowInputs D a).image (fun i => i+b)) ∪
    ((lowInputs D b).image (fun j => a+j))).filter (forced D z)

/-- One omitted scalar per distinct forbidden output column, even when a column occurs twice. -/
theorem distinct_row_price (D : Finset ℕ) (a b z : ℕ) :
    (keepLeft D a b z).card + (keepRight D a b z).card + (forcedRows D a b z).card =
       (lowInputs D a).card+(lowInputs D b).card := by
  let l := lowInputs D a \ keepLeft D a b z
  let r := lowInputs D b \ keepRight D a b z
  let L := l.image (fun i => i+b)
  let R := r.image (fun j => a+j)
  have hL : L.card=l.card := Finset.card_image_of_injective _ (fun x y hh => by omega)
  have hR : R.card=r.card := Finset.card_image_of_injective _ (fun x y hh => by omega)
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro t hl hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hr
    obtain ⟨hi1,hi2⟩ := Finset.mem_sdiff.mp hi
    exact hi2 (Finset.mem_filter.mpr ⟨hi1,Or.inr ⟨j,(Finset.mem_sdiff.mp hj).1,he⟩⟩)
  have eq : L ∪ R=forcedRows D a b z := by
    ext t
    constructor
    · intro ht
      rcases Finset.mem_union.mp ht with ht|ht
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hi',nh⟩ := Finset.mem_sdiff.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi'),?_⟩
        by_contra hn
        exact nh (Finset.mem_filter.mpr ⟨hi',Or.inl hn⟩)
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hj',nh⟩ := Finset.mem_sdiff.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj'),?_⟩
      by_contra hn
      exact nh (Finset.mem_filter.mpr ⟨hj',hn⟩)
    intro ht
    obtain ⟨hmain,hf⟩ := Finset.mem_filter.mp ht
    by_cases hh : hasRight D a b t
    · obtain ⟨j,hj,rfl⟩ := hh
      apply Finset.mem_union_right
      apply Finset.mem_image_of_mem
      exact Finset.mem_sdiff.mpr ⟨hj, fun ha => ((Finset.mem_filter.mp ha).2) hf⟩
    rcases Finset.mem_union.mp hmain with hl|hr
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      apply Finset.mem_union_left
      apply Finset.mem_image_of_mem
      apply Finset.mem_sdiff.mpr ⟨hi,?_⟩
      intro hbad
      exact ((Finset.mem_filter.mp hbad).2).elim (fun hn => hn hf) hh
    exact (hh (Finset.mem_image.mp hr)).elim
  have hc := Finset.card_union_of_disjoint dis
  rw [eq,hL,hR] at hc
  have hj := Finset.card_sdiff_add_card_eq_card (show keepLeft D a b z ⊆ lowInputs D a from Finset.filter_subset ..)
  have hk := Finset.card_sdiff_add_card_eq_card (show keepRight D a b z ⊆ lowInputs D b from Finset.filter_subset ..)
  dsimp only [l,r] at hc
  omega

theorem charged_product (h : GateRows V D e) (hr : Recorded s D e)
    (hp : GateInput V p) (hq : GateInput V q) (ha : p.natDegree=a) (hb : q.natDegree=b)
    (hz : (rowRemainder D e (p*q)).natDegree≤z) :
    ∃ t : Finset ℝ, s⊆t ∧ Known t (p*q) ∧
      t.card ≤ s.card + (keepLeft D a b z).card + (keepRight D a b z).card := by
  let u := recordRows s (keepLeft D a b z) p
  let t := recordRows u (keepRight D a b z) q
  have hu : s⊆u := incl_record ..
  have ht : u⊆t := incl_record ..
  obtain ⟨hP,hQ⟩ := forced_recovery h (hr.mono (hu.trans ht)) hp hq ha hb hz
    (fun i hi => scalars_mono ht (record_known s p hi)) (fun j hj => record_known u q hj)
  exact ⟨t,hu.trans ht,hP.mul hQ,(record_size ..).trans (Nat.add_le_add_right (record_size ..) _)⟩

def price (D : Finset ℕ) (a b z : ℕ) :=
  min ((keepLeft D a b z).card+(keepRight D a b z).card) (openRows D a b z).card

def spent : GateWord → ℕ
  | [] => 0
  | (a,b,z)::l => spent l + price (gatePivots l) a b z

theorem sharpen {l : GateWord} (h : GateHistory l V) : Funded V (gatePivots l) (spent l) := by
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
    change Funded _ (insert z _) (spent l+price _ a b z)
    unfold price
    rw [min_def]
    split <;> rename_i hc
    · obtain ⟨t,ht,hf,hc'⟩ := charged_product hg hr hp hq ha hb hz.le
      have hi := hr.mono ht
      exact ⟨_,t,hs,hi.with_column (hi.pay_product hf) z,by omega⟩
    subst a;subst b
    have hh := hr.pay_rows hg prev.program (show SameRow V p.natDegree p from ⟨hp.mem,hp.monic,rfl⟩)
      (show SameRow V q.natDegree q from ⟨hq.mem,hq.monic,rfl⟩) rfl hw hd he
    exact ⟨_,_,hs,(hr.mono (incl_record ..)).with_column hh z,
      (record_size ..).trans (Nat.add_le_add_right hk _)⟩

theorem exact56_bound {l : GateWord} (h : GateHistory l V) (hp : p ∈ V)
    (hd : p.natDegree=56) (hi : AlgebraicIndependent ℚ (fun j : Fin 57 => p.coeff j.val)) :
    57≤spent l+((gatePivots l).filter (fun j => j≤56)).card :=
  (RealHistory.actual_end_test (sharpen h) hp hd (by decide) hi).2

#print axioms distinct_row_price
#print axioms forced_recovery
#print axioms sharpen
#print axioms exact56_bound
end
end MF25.ChapterSix.ForcedHigh
