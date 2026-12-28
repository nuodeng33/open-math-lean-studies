module
public import StructureCompetition.PencilSelection.GateCeiling

@[expose] public section

-- OriginalHistory56.lean
section
/-! Chapter 6: necessary history restrictions for *actual* eight-product programs
on generic degree-56 coefficient vectors, before the monic/centered change of slice.
No claim that every surviving discrete history is dominant.  Faithful generalization
of RecordedScalars.forty_five_parameters, RecordedColumns.Recorded.finish, and
GateCeiling.GateHistory.length_seven from the frozen original program replay. -/
namespace MF25.ChapterSix.RealHistory
open Polynomial StructureCompetition.PencilSelection Submodule Module
open scoped Polynomial
noncomputable section
variable {s : Finset ℝ} {p q : ℝ[X]} {V W : Reg} {D : Finset ℕ}
variable {e f : ℕ → ℝ[X]} {d k z : ℕ} {l : GateWord}

theorem independent_cost {n : ℕ}
    (hi : AlgebraicIndependent ℚ (fun j : Fin n => p.coeff j.val))
    (h : Known s p) : n ≤ s.card := by
  let v (j : Fin n) := p.coeff j.val
  let M := AlgebraicIndependent.matroid ℚ ℝ
  have hv : M.Indep (Set.range v) := AlgebraicIndependent.matroid_indep_iff.mpr
    ((algebraicIndependent_subtype_range hi.injective).mpr hi)
  have he : Set.range v ⊆ M.closure (s : Set ℝ) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (scalar_algebraic (h i.val))
  have hd := M.eRk_mono he
  rw [M.eRk_closure_eq,hv.eRk_eq_encard,hi.injective.encard_range,
    ENat.card_eq_coe_fintype_card,Fintype.card_fin] at hd
  have hb := hd.trans (M.eRk_le_encard _)
  rw [Set.encard_coe_eq_coe_finsetCard] at hb
  exact_mod_cast hb

theorem actual_end_test (h : Funded V D k) (hp : p ∈ V) (hd : p.natDegree = d)
    (hpos : 0 < d) (hi : AlgebraicIndependent ℚ (fun i : Fin (d+1) => p.coeff i.val)) :
    d ∈ D ∧ d+1 ≤ k+(D.filter (fun i=>i≤d)).card := by
  obtain ⟨e,s,hg,hr,hk⟩ := h
  have hn : p ≠ 0 := by intro he;rw [he,natDegree_zero] at hd;omega
  refine ⟨hd ▸ hg.shape p hp hn, ?_⟩
  let A := D.filter (fun i=>i≤d)
  have he : Known (recordRows s A p) p := by
    refine (hr.mono (incl_record ..)).recover hg hp ?_
    intro i hi
    rcases le_or_gt i d with hu|hu
    · exact record_known _ _ (Finset.mem_filter.mpr ⟨hi,hu⟩)
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu)]
    exact (scalars _).zero_mem
  exact (independent_cost hi he).trans ((record_size ..).trans (Nat.add_le_add_right hk _))

/-- A new pivot above the chosen target degree cannot change that target slice.
This is about the actual register spaces, not a formal multiplicative degree cap. -/
theorem pivot_slice_stable (h : GateRows V D e) (h' : GateRows W (insert z D) f)
    (hle : V ≤ W) (hz : p.natDegree < z) : p ∈ W ↔ p ∈ V := by
  refine ⟨fun hp => ?_,fun hp => hle hp⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h.enter hn
  have h₃ := h'.shape _ (W.sub_mem hp (hle (h.proj_mem p))) h₁
  have h₄ := (Finset.mem_insert.mp h₃).resolve_right h₂
  change (rowRemainder D e p).natDegree = z at h₄
  have hh := h.rem_degree p
  omega

def Room56 (l : GateWord) (r : ℕ) : Prop :=
  56 ≤ gateHeight (gatePivots l) * 2^r ∧ l.length^2 ≤ gateSpent l + l.length + 9

theorem pre_room (h : GateHistory l V) {a b z r : ℕ} (hm : Move (gatePivots l) a b z)
    (hr : Room56 ((a,b,z)::l) r) : Room56 l (r+1) := by
  obtain ⟨hd,hk⟩ := hr
  rw [gatePivots] at hd
  rw [gateSpent,List.length_cons,add_sq] at hk
  refine ⟨?_,by have := h.ceiling hm;omega⟩
  rw [pow_succ',←mul_assoc]
  exact hd.trans (Nat.mul_le_mul_right _ hm.doubles)

theorem length_eight (h : GateHistory l V) (hl : l.length ≤ 8)
    (hp : p ∈ V) (hd : p.natDegree = 56)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val)) :
    l.length = 8 ∧ Room56 l 0 := by
  obtain ⟨hz,hk⟩ := actual_end_test h.funded hp hd (by decide) hi
  have hc := Finset.card_filter_le (gatePivots l) (fun i => i ≤ 56)
  rw [h.card] at hc
  have hs := h.spent_le
  have he : l.length = 8 := by
    by_contra hn
    have hh := Nat.pow_le_pow_left (show l.length ≤ 7 by omega) 2
    omega
  refine ⟨he,?_,?_⟩
  · rw [pow_zero,mul_one]
    exact Finset.le_sup (f := id) hz
  rw [he] at hc ⊢
  omega

/-- If all 57 raw coordinates are independent, the actual last new pivot is at most 56,
even if older gates had degrees higher than 56. -/
theorem last_at_most {a b z : ℕ} (h : GateHistory ((a,b,z)::l) W) (hl : l.length ≤ 7)
    (hp : p ∈ W) (hd : p.natDegree = 56)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val)) : z ≤ 56 := by
  by_contra! hz
  cases h with
  | push prev _ _ _ _ _ _ paid =>
    obtain ⟨e,_,old,_,_⟩ := prev.funded
    obtain ⟨f,_,new',_,_⟩ := paid
    have hprev := (pivot_slice_stable old new' le_sup_left (hd.trans_lt hz)).mp hp
    have hh := (length_eight prev (by omega) hprev hd hi).1
    omega

theorem original_program_history56 (h : Program initial 8 V) (hp : p ∈ V)
    (hd : p.natDegree = 56)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val)) :
    ∃ a b z l, GateHistory ((a,b,z)::l) V ∧ l.length=7 ∧ z≤56 ∧
      Room56 ((a,b,z)::l) 0 ∧ 56∈gatePivots ((a,b,z)::l) ∧
      57≤gateSpent ((a,b,z)::l) + ((gatePivots ((a,b,z)::l)).filter (fun i=>i≤56)).card := by
  obtain ⟨l,hh,hn⟩ := recorded_history h
  obtain ⟨hlen,hr⟩ := length_eight hh hn hp hd hi
  obtain ⟨hd₁,hd₂⟩ := actual_end_test hh.funded hp hd (by decide) hi
  cases l with
  | nil => simp at hlen
  | cons x l =>
    obtain ⟨a,b,z⟩ := x
    rw [List.length_cons] at hlen
    exact ⟨a,b,z,l,hh,by omega,last_at_most hh (by omega) hp hd hi,hr,hd₁,hd₂⟩

#print axioms pivot_slice_stable
#print axioms pre_room
#print axioms original_program_history56
end
end MF25.ChapterSix.RealHistory
end

-- ForcedHighColumns.lean
section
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
end

-- HighLowBudget.lean
section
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
end

-- PackedBudget.lean
section
/-! BELLMAN § product-space rank: form the genuine coefficient subspace
  spanned by the old rows and their admissible pair products. -/
namespace MF25.ChapterSix.PackedBudget
open Polynomial Submodule StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
variable {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {s : Finset ℝ}
variable {p q : ℝ[X]} {z : ℕ}
def hull (V : Reg) : List ℝ[X] → Reg
  | [] => V
  | f::L => augment (hull V L) f

theorem hull_left (V : Reg) (L : List ℝ[X]) : V ≤ hull V L := by
  induction L with
  | nil => exact le_rfl
  | cons f l ih => exact ih.trans le_sup_left

theorem hull_mem {L : List ℝ[X]} (hp : p∈L) (V : Reg) : p ∈ hull V L := by
  induction L with
  | nil => simp at hp
  | cons f L ih =>
    rcases List.mem_cons.mp hp with rfl|hh
    · exact new_mem _ _
    exact old_mem (ih hh)

theorem hull_le {L : List ℝ[X]} {U V : Reg} (h : U≤V)
    (hl : ∀ p ∈ L, p∈V) : hull U L ≤ V := by
  induction L with
  | nil => exact h
  | cons p l ih =>
    exact augment_le (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))
      (hl _ List.mem_cons_self)

theorem blank : GateRows (⊥ : Reg) ∅ (fun _ => 0) := by
  constructor <;> simp

theorem extend {L : List ℝ[X]} (h : GateRows V D e) (hr : Recorded s D e)
    (hL : ∀ f ∈ L, Known s f) :
    ∃ (J : Finset ℕ) (r : ℕ→ℝ[X]), D⊆J ∧ GateRows (hull V L) J r ∧ Recorded s J r ∧
      J.card ≤ D.card+L.length := by
  induction L with
  | nil => exact ⟨D,e,Finset.Subset.refl _,h,hr,by simp⟩
  | cons f L ih =>
    obtain ⟨J,r,hd,hh,hr',hk⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem f hq))
    have hf := hL f List.mem_cons_self
    by_cases he : f∈hull V L
    · refine ⟨J,r,hd,?_,hr',by simp only [List.length_cons];omega⟩
      change GateRows (augment (hull V L) f) J r
      rwa [show augment (hull V L) f = hull V L from le_antisymm (augment_le le_rfl he) le_sup_left]
    let z := (rowRemainder J r f).natDegree
    obtain ⟨_,_,_,_,hw⟩ := hh.new_column he
    exact ⟨insert z J,_,hd.trans (Finset.subset_insert ..),hw,
      hr'.with_column (hr'.pay_product hf) z,by
        have hc := Finset.card_insert_le z J; simp only [List.length_cons];omega⟩

theorem packed_rank {L : List ℝ[X]} (hL : ∀ f ∈ L, Known s f) (u : ℕ) :
    ∃ (J : Finset ℕ) (r : ℕ → ℝ[X]), GateRows (hull ⊥ L) J r ∧ Recorded s J r ∧
      J.card ≤ min L.length (u+1+(L.filter fun f => decide (u < f.natDegree)).length) := by
  let lo := L.filter fun f => decide (f.natDegree≤u)
  let hi := L.filter fun f => decide (u<f.natDegree)
  have hlo (f) (hf : f∈lo) : f∈L ∧ f.natDegree≤u := by simpa [lo] using hf
  have hhi (f) (hf : f∈hi) : f∈L ∧ u<f.natDegree := by simpa [hi] using hf
  have inc (f) (hf : f∈L) : f∈lo ∨ f∈hi := by
    rcases le_or_gt f.natDegree u with hh|hh
    · exact Or.inl (by simp [lo,hf,hh])
    exact Or.inr (by simp [hi,hf,hh])
  have hdim : bounded (hull ⊥ lo) u := by
    have aux (l : List ℝ[X]) (hl : ∀ f∈l, f.natDegree≤u) : bounded (hull ⊥ l) u := by
      induction l with
      | nil =>
        intro f hf
        have he : f=0 := by simpa [hull] using hf
        simp [he]
      | cons f l ih =>
        exact bounded_augment (ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)))
          (hl _ List.mem_cons_self)
    exact aux lo (fun f hf => (hlo f hf).2)
  obtain ⟨J₀,r₀,_,h₀,hr₀,hk₀⟩ := extend blank (s:=s) (L:=lo) (by simp [Recorded])
    (fun f hf => hL f (hlo f hf).1)
  have hsub : J₀⊆Finset.range (u+1) := by
    intro i hi
    apply Finset.mem_range.mpr
    have hh := hdim _ (h₀.stored i hi)
    rw [h₀.degree hi] at hh;omega
  obtain ⟨J,r,_,hR,hr,hk⟩ := extend h₀ hr₀ (L:=hi) (fun f hf => hL f (hhi f hf).1)
  have eq : hull (hull ⊥ lo) hi=hull ⊥ L := by
    apply le_antisymm (hull_le (hull_le bot_le (fun f hf => hull_mem (hlo f hf).1 _))
      (fun f hf => hull_mem (hhi f hf).1 _))
    apply hull_le bot_le
    intro f hf
    rcases inc f hf with h'|h'
    · exact hull_left _ _ (hull_mem h' _)
    exact hull_mem h' _
  rw [eq] at hR
  refine ⟨J,r,hR,hr,le_min ?_ ?_⟩
  · have hc : lo.length+hi.length=L.length := by
      change (L.filter _).length+(L.filter _).length=L.length
      clear * - L u
      induction L with
      | nil => rfl
      | cons f l ih =>
        by_cases hx : f.natDegree≤u
        · simp [hx,not_lt_of_ge hx];omega
        simp [hx,lt_of_not_ge hx];omega
    simp at hk₀
    omega
  have hh := Finset.card_le_card hsub;rw [Finset.card_range] at hh
  exact hk.trans (Nat.add_le_add_right hh _)

variable {a b i j : ℕ}
def pairRows (D : Finset ℕ) (a b : ℕ) := (D ×ˢ D).filter fun v =>
  0 < v.2 ∧ v.2≤v.1 ∧ v.1≤a ∧ v.2≤b
def family (D : Finset ℕ) (e : ℕ → ℝ[X]) (a b : ℕ) : List ℝ[X] :=
   D.toList.map e ++ (pairRows D a b).toList.map (fun v => e v.1 * e v.2)

theorem in_old (hd : i ∈ D) : e i ∈ hull ⊥ (family D e a b) :=
  hull_mem (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hd,rfl⟩))) _

theorem in_pair (hi : i∈D) (hj : j∈D) (hij : j ≤ i) (hpos : 0 < j) (hx : i≤a) (hy : j≤b) :
    e i * e j ∈ hull ⊥ (family D e a b) := by
  apply hull_mem (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(i,j),?_,rfl⟩))) _
  exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hpos,hij,hx,hy⟩)

theorem old_le (h : GateRows V D e) : V ≤ hull ⊥ (family D e a b) := by
  intro f hf
  rw [← h.reconstruct hf,rowProjection]
  exact (hull ⊥ (family D e a b)).sum_mem (fun i hi => mul_C_mem _ (in_old hi))

theorem in_product (h : GateRows V D e) (hp : GateInput V p) (hq : GateInput V q)
    (ha : p.natDegree=a) (hb : q.natDegree=b) (ho : b≤a) :
    p*q ∈ hull ⊥ (family D e a b) := by
  let W := hull ⊥ (family D e a b)
  rw [← h.reconstruct hp.mem,← h.reconstruct hq.mem]
  rw [rowProjection,rowProjection,Finset.sum_mul]
  apply W.sum_mem
  intro i hi
  rw [Finset.mul_sum];apply W.sum_mem;intro j hj
  have hs : C (p.coeff i) * e i * (C (q.coeff j) * e j) =
      C (p.coeff i * q.coeff j) * (e i*e j) := by rw [map_mul];ring
  rw [hs]
  by_cases hpi : p.coeff i=0
  · simp [hpi]
  by_cases hqj : q.coeff j=0
  · simp [hqj]
  have hi' : 0 < i := by
    by_contra! hx
    have hh : i=0 := by omega
    exact hpi (hh ▸ hp.vanishes)
  have hj' : 0 < j := by
    by_contra! hx
    have hh : j=0 := by omega
    exact hqj (hh ▸ hq.vanishes)
  have hi'' := (le_natDegree_of_ne_zero hpi).trans_eq ha
  have hj'' := (le_natDegree_of_ne_zero hqj).trans_eq hb
  apply mul_C_mem
  rcases le_total j i with hh|hh
  · exact in_pair hi hj hh hj' hi'' hj''
  rw [mul_comm]
  exact in_pair hj hi hh hi' (hj''.trans ho) (hh.trans hj'')

theorem family_recorded (hr : Recorded s D e) : ∀ f ∈ family D e a b, Known s f := by
  intro f h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact hr _ (Finset.mem_toList.mp hi)
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp h
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hij)).1
  exact (hr i hi).mul (hr j hj)

def newBelow (J D : Finset ℕ) (z : ℕ) := (J \ D).filter (fun i => i<z)
def highRows (D : Finset ℕ) (a b z : ℕ) :=
  (((pairRows D a b).image (fun v => v.1+v.2)) \ D).filter (fun t => z<t)

theorem reduced_price {w : ℝ[X]} {J : Finset ℕ} {r : ℕ→ℝ[X]}
    (H : GateRows (hull ⊥ (family D e a b)) J r) (hr : Recorded s J r)
    (hm : w.Monic) (hd : w.natDegree=z) (h₀ : ∀ i∈D, w.coeff i=0)
    (hw : w∈hull ⊥ (family D e a b)) :
    Known (recordRows s (newBelow J D z) w) w := by
  apply (hr.mono (incl_record ..)).recover H hw
  intro i hi
  rcases lt_trichotomy i z with he|he|he
  · by_cases hD : i∈D
    · rw [h₀ _ hD];exact (scalars _).zero_mem
    exact record_known _ _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hD⟩,he⟩)
  · rw [he,←hd,hm.coeff_natDegree];exact (scalars _).one_mem
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt he)]
  exact (scalars _).zero_mem

theorem high_forced {J : Finset ℕ} {r : ℕ→ℝ[X]} (h : GateRows V D e)
    (H : GateRows (hull ⊥ (family D e a b)) J r) :
    highRows D a b z ⊆ J := by
  intro t ht
  obtain ⟨hm,_⟩ := Finset.mem_filter.mp ht
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hm).1
  obtain ⟨⟨hi,hj⟩,hp,hle,ha,hb⟩ := (Finset.mem_filter.mp hv).imp_left Finset.mem_product.mp
  obtain hni : e v.1 ≠ 0 := by
    intro he;have hh := h.top hi;rw [he,coeff_zero] at hh;exact zero_ne_one hh
  obtain hnj : e v.2 ≠ 0 := by
    intro he;have hh := h.top hj;rw [he,coeff_zero] at hh;exact zero_ne_one hh
  have hh := H.shape _ (in_pair hi hj hle hp ha hb) (mul_ne_zero hni hnj)
  rwa [natDegree_mul hni hnj,h.degree hi,h.degree hj] at hh

theorem low_rank_cost {J : Finset ℕ} (hD : D ⊆ J) (hz : z∈J) (hzD : z∉D)
    (hhi : highRows D a b z ⊆ J) :
    (newBelow J D z).card+D.card+1+(highRows D a b z).card ≤ J.card := by
  let L := newBelow J D z
  let R := highRows D a b z
  have one (v : ℕ) (hv : v∈L) : v∈J ∧ v∉D ∧ v<z := by
    obtain ⟨h,hv'⟩ := Finset.mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
    exact ⟨h₁,h₂,hv'⟩
  have two (v : ℕ) (hv : v∈R) : v∉D ∧ z<v := by
    obtain ⟨h,hv'⟩ := Finset.mem_filter.mp hv
    exact ⟨(Finset.mem_sdiff.mp h).2,hv'⟩
  have d₁ : Disjoint L D := Finset.disjoint_left.mpr (fun _ hx => (one _ hx).2.1)
  have hz' : z∉L ∪ D := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (lt_irrefl z) (one _ h).2.2
    exact hzD h
  have d₂ : Disjoint (insert z (L ∪ D)) R := by
    apply Finset.disjoint_left.mpr
    intro v hv hr
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact (lt_irrefl _) (two _ hr).2
    rcases Finset.mem_union.mp hv with hv|hv
    · exact (one _ hv).2.2.asymm (two _ hr).2
    exact (two _ hr).1 hv
  have sub : insert z (L ∪ D) ∪ R ⊆ J := by
    intro v h
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_insert.mp h with rfl|h
      · exact hz
      rcases Finset.mem_union.mp h with h|h
      · exact (one _ h).1
      exact hD h
    exact hhi h
  simpa only [Finset.card_union_of_disjoint d₂,Finset.card_insert_of_notMem hz',
    Finset.card_union_of_disjoint d₁] using Finset.card_le_card sub

def rowDegrees (D : Finset ℕ) (a b : ℕ) : List ℕ :=
   D.toList ++ (pairRows D a b).toList.map (fun v => v.1+v.2)

theorem family_degrees (h : GateRows V D e) :
    (family D e a b).map natDegree = rowDegrees D a b := by
  rw [family,rowDegrees,List.map_append,List.map_map,List.map_map]
  apply congrArg₂ List.append
  · conv_rhs => rw [←List.map_id D.toList]
    exact List.map_congr_left (fun i hi => h.degree (Finset.mem_toList.mp hi))
  apply List.map_congr_left;intro v hv
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1
  obtain hni : e v.1 ≠ 0 := by
    intro he;have hh := h.top hi;rw [he,coeff_zero] at hh;exact zero_ne_one hh
  obtain hnj : e v.2 ≠ 0 := by
    intro he;have hh := h.top hj;rw [he,coeff_zero] at hh;exact zero_ne_one hh
  change (e v.1 * e v.2).natDegree=v.1+v.2
  rw [natDegree_mul hni hnj,h.degree hi,h.degree hj]

def packFee (D : Finset ℕ) (a b z cut : ℕ) : ℕ :=
  let deg := rowDegrees D a b
  min deg.length (cut+1+(deg.filter fun d => decide (cut<d)).length) -
     (D.card+1+(highRows D a b z).card)

theorem pack_column {a b z : ℕ} (h : GateRows V D e) (hr : Recorded s D e)
    (hp : GateInput V p) (hq : GateInput V q) (ha : p.natDegree=a) (hb : q.natDegree=b)
    (ho : b≤a) (hn : p*q∉V) (hz : (rowRemainder D e (p*q)).natDegree=z) (cut : ℕ) :
    ∃ t : Finset ℝ, s⊆t ∧ Known t (reducedColumn D e (p*q)) ∧ t.card ≤ s.card + packFee D a b z cut := by
  let w := reducedColumn D e (p*q)
  obtain ⟨hw,hd,hzero,haug,_⟩ := h.new_column hn
  rw [hz] at hd
  let L := family D e a b
  obtain ⟨J,r,H,Hr,hk⟩ := packed_rank (L:=L) (family_recorded hr) cut
  have hold := old_le (a:=a) (b:=b) h
  have hw' : w ∈ hull ⊥ L := by
    have hup := augment_le hold (in_product h hp hq ha hb ho)
    rw [haug] at hup
    exact hup (new_mem V w)
  have hjz : z∈J := hd ▸ H.shape _ hw' hw.ne_zero
  have hD : D⊆J := fun i hi => h.degree hi ▸ H.shape _ (hold (h.stored i hi))
    (by intro he;have hh := h.top hi;rw [he,coeff_zero] at hh;exact zero_ne_one hh)
  have low := low_rank_cost hD hjz (hz ▸ (h.enter hn).2) (high_forced (a:=a) (b:=b) h H)
  have deg := family_degrees (a:=a) (b:=b) h
  change L.map natDegree=rowDegrees D a b at deg
  have len : L.length=(rowDegrees D a b).length := by rw [←deg,List.length_map]
  have len' : (L.filter fun f => decide (cut < f.natDegree)).length =
      ((rowDegrees D a b).filter fun d => decide (cut<d)).length := by
    rw [←deg,List.filter_map,List.length_map]
    rfl
  rw [len,len'] at hk
  exact ⟨_,incl_record ..,reduced_price H Hr hw hd hzero hw',
    (record_size ..).trans (Nat.add_le_add_left (by simp only [packFee];omega) _)⟩

#print axioms packed_rank
#print axioms in_product
#print axioms family_degrees
#print axioms pack_column
end
end MF25.ChapterSix.PackedBudget
end

-- PackedSupport.lean
section
namespace MF25.ChapterSix.PackedSupport
open Polynomial Submodule StructureCompetition.PencilSelection MF25.ChapterSix.PackedBudget
open scoped Polynomial
noncomputable section
variable {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {s : Finset ℝ}
variable {p q : ℝ[X]} {a b z i j : ℕ}
theorem product_in {W : Reg} (h : GateRows V D e) (hp : GateInput V p) (hq : GateInput V q)
    (ha : p.natDegree=a) (hb : q.natDegree=b) (ho : b≤a)
    (pairs : ∀ i j, i∈D → j∈D → j ≤ i → 0 < j → i≤a → j≤b → e i*e j∈W) : p*q ∈ W := by
  rw [← h.reconstruct hp.mem,← h.reconstruct hq.mem]
  rw [rowProjection,rowProjection,Finset.sum_mul]
  apply W.sum_mem
  intro i hi
  rw [Finset.mul_sum];apply W.sum_mem;intro j hj
  have hs : C (p.coeff i) * e i * (C (q.coeff j) * e j) =
      C (p.coeff i * q.coeff j) * (e i*e j) := by rw [map_mul];ring
  rw [hs]
  by_cases hpi : p.coeff i=0
  · simp [hpi]
  by_cases hqj : q.coeff j=0
  · simp [hqj]
  have hi' : 0 < i := by
    by_contra! hx
    have hh : i=0 := by omega
    exact hpi (hh ▸ hp.vanishes)
  have hj' : 0 < j := by
    by_contra! hx
    have hh : j=0 := by omega
    exact hqj (hh ▸ hq.vanishes)
  have hi'' := (le_natDegree_of_ne_zero hpi).trans_eq ha
  have hj'' := (le_natDegree_of_ne_zero hqj).trans_eq hb
  apply mul_C_mem
  rcases le_total j i with hh|hh
  · exact pairs _ _ hi hj hh hj' hi'' hj''
  rw [mul_comm]
  exact pairs _ _ hj hi hh hi' (hj''.trans ho) (hh.trans hj'')


def oldHead (D : Finset ℕ) (i j : ℕ) : Prop :=
  ∃ x∈D, ∃ y∈D, x+y∈D ∧ y≤x ∧ i≤x ∧ j≤y
instance (D : Finset ℕ) (i j : ℕ) : Decidable (oldHead D i j) := by unfold oldHead;infer_instance
def allPairs (D : Finset ℕ) (a b : ℕ) := (D ×ˢ D).filter fun v =>
  0 < v.2 ∧ v.2 ≤ v.1 ∧ ((v.1≤a ∧ v.2≤b) ∨ oldHead D v.1 v.2)
def allFamily (D : Finset ℕ) (e : ℕ → ℝ[X]) (a b : ℕ) : List ℝ[X] :=
  1 :: X :: (allPairs D a b).toList.map (fun v => e v.1*e v.2)

theorem pair_all (hi : i∈D) (hj : j∈D) (hle : j ≤ i) (hpos : 0 < j)
    (h : (i≤a ∧ j≤b) ∨ oldHead D i j) : e i*e j∈hull ⊥ (allFamily D e a b) := by
  apply hull_mem _ _
  apply List.mem_cons_of_mem;apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hpos,hle,h⟩),rfl⟩

theorem original_support {l : GateWord} (hist : GateHistory l V) (H : GateRows V D e) :
    V ≤ hull ⊥ (allFamily D e a b) := by
  let W := hull ⊥ (allFamily D e a b)
  suffices base : ∀ {u : GateWord} {U : Reg}, GateHistory u U → U≤V → U≤W from base hist le_rfl
  intro u U h
  induction h with
  | start =>
    intro _
    change augment _ _ ≤ _
    apply augment_le
    · apply (span_singleton_le_iff_mem _ _).mpr
      exact hull_mem (L:=allFamily D e a b) List.mem_cons_self _
    exact hull_mem (L:=allFamily D e a b) (List.mem_cons_of_mem _ List.mem_cons_self) _
  | @push l U p q x y z prev hp hq hx hy hn hm paid ih =>
    intro hUV
    have hU : U≤V := le_trans le_sup_left hUV
    apply augment_le (ih hU)
    have hp' : GateInput V p := ⟨hU hp.mem,hp.monic,hp.positive,hp.vanishes⟩
    have hq' : GateInput V q := ⟨hU hq.mem,hq.monic,hq.positive,hq.vanishes⟩
    have hpx : x∈D := hx ▸ H.shape p hp'.mem hp.monic.ne_zero
    have hqy : y∈D := hy ▸ H.shape q hq'.mem hq.monic.ne_zero
    have hxy := H.shape (p*q) (hUV (new_mem U (p*q))) (mul_ne_zero hp.monic.ne_zero hq.monic.ne_zero)
    rw [natDegree_mul hp.monic.ne_zero hq.monic.ne_zero,hx,hy] at hxy
    exact product_in H hp' hq' hx hy hm.2.2.2.1 (fun i j hi hj hji hp' hi' hj' =>
      pair_all hi hj hji hp' (Or.inr ⟨x,hpx,y,hqy,hxy,hm.2.2.2.1,hi',hj'⟩))

theorem new_product (H : GateRows V D e) (hp : GateInput V p) (hq : GateInput V q)
    (ha : p.natDegree=a) (hb : q.natDegree=b) (ho : b≤a) :
    p*q ∈ hull ⊥ (allFamily D e a b) :=
  product_in H hp hq ha hb ho (fun _ _ hi hj hji hh hi' hj' => pair_all hi hj hji hh (Or.inl ⟨hi',hj'⟩))

theorem all_recorded (hr : Recorded s D e) : ∀ f ∈ allFamily D e a b, Known s f := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl|hf
  · simpa only [pow_zero] using known_X_pow s 0
  rcases List.mem_cons.mp hf with rfl|hf
  · simpa only [pow_one] using known_X_pow s 1
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1
  exact (hr _ hi).mul (hr _ hj)

def degrees (D : Finset ℕ) (a b : ℕ) : List ℕ :=
   0 :: 1 :: (allPairs D a b).toList.map (fun v => v.1+v.2)

theorem degrees_exact (h : GateRows V D e) :
    (allFamily D e a b).map natDegree = degrees D a b := by
  simp only [allFamily,degrees,List.map_cons,natDegree_one,natDegree_X,List.map_map,List.cons.injEq,
    true_and]
  apply List.map_congr_left;intro v hv
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1
  obtain hni : e v.1 ≠ 0 := by
    intro he;have hh := h.top hi;rw [he,coeff_zero] at hh;exact zero_ne_one hh
  obtain hnj : e v.2 ≠ 0 := by
    intro he;have hh := h.top hj;rw [he,coeff_zero] at hh;exact zero_ne_one hh
  change (e v.1 * e v.2).natDegree=v.1+v.2
  rw [natDegree_mul hni hnj,h.degree hi,h.degree hj]
def globalFee (D : Finset ℕ) (a b z cut : ℕ) : ℕ :=
  let deg := degrees D a b
  min deg.length (cut+1+(deg.filter fun d => decide (cut<d)).length) -
     (D.card+1+(highRows D a b z).card)
theorem reduced_any {W : Reg} {w : ℝ[X]} {J : Finset ℕ} {r : ℕ→ℝ[X]}
    (H : GateRows (W) J r) (hr : Recorded s J r)
    (hm : w.Monic) (hd : w.natDegree=z) (h₀ : ∀ i∈D, w.coeff i=0)
    (hw : w∈W) :
    Known (recordRows s (newBelow J D z) w) w := by
  apply (hr.mono (incl_record ..)).recover H hw
  intro i hi
  rcases lt_trichotomy i z with he|he|he
  · by_cases hD : i∈D
    · rw [h₀ _ hD];exact (scalars _).zero_mem
    exact record_known _ _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hD⟩,he⟩)
  · rw [he,←hd,hm.coeff_natDegree];exact (scalars _).one_mem
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt he)]
  exact (scalars _).zero_mem


theorem original_column {l : GateWord} (hist : GateHistory l V) {a b z : ℕ} (h : GateRows V D e) (hr : Recorded s D e)
    (hp : GateInput V p) (hq : GateInput V q) (ha : p.natDegree=a) (hb : q.natDegree=b)
    (ho : b≤a) (hn : p*q∉V) (hz : (rowRemainder D e (p*q)).natDegree=z) (cut : ℕ) :
    ∃ t : Finset ℝ, s⊆t ∧ Known t (reducedColumn D e (p*q)) ∧ t.card ≤ s.card + globalFee D a b z cut := by
  let w := reducedColumn D e (p*q)
  obtain ⟨hw,hd,hzero,haug,_⟩ := h.new_column hn
  rw [hz] at hd
  let L := allFamily D e a b
  obtain ⟨J,r,H,Hr,hk⟩ := packed_rank (L:=L) (all_recorded hr) cut
  have hold := original_support (a:=a) (b:=b) hist h
  have hw' : w ∈ hull ⊥ L := by
    have hup := augment_le hold (new_product h hp hq ha hb ho)
    rw [haug] at hup
    exact hup (new_mem V w)
  have hjz : z∈J := hd ▸ H.shape _ hw' hw.ne_zero
  have hD : D⊆J := fun i hi => h.degree hi ▸ H.shape _ (hold (h.stored i hi))
    (by intro he;have hh := h.top hi;rw [he,coeff_zero] at hh;exact zero_ne_one hh)
  have high : highRows D a b z ⊆ J := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
    obtain ⟨⟨hi,hj⟩,hp',hle,ha',hb'⟩ := (Finset.mem_filter.mp hv).imp_left Finset.mem_product.mp
    have ni : e v.1≠0 := by intro he;have hh := h.top hi;rw [he,coeff_zero] at hh;exact zero_ne_one hh
    have nj : e v.2≠0 := by intro he;have hh := h.top hj;rw [he,coeff_zero] at hh;exact zero_ne_one hh
    have hh := H.shape _ (pair_all hi hj hle hp' (Or.inl ⟨ha',hb'⟩)) (mul_ne_zero ni nj)
    rwa [natDegree_mul ni nj,h.degree hi,h.degree hj] at hh
  have low := low_rank_cost hD hjz (hz ▸ (h.enter hn).2) high
  have deg := degrees_exact (a:=a) (b:=b) h
  change L.map natDegree=degrees D a b at deg
  have len : L.length=(degrees D a b).length := by rw [←deg,List.length_map]
  have len' : (L.filter fun f => decide (cut < f.natDegree)).length =
      ((degrees D a b).filter fun d => decide (cut<d)).length := by
    rw [←deg,List.filter_map,List.length_map]
    rfl
  rw [len,len'] at hk
  exact ⟨_,incl_record ..,reduced_any H Hr hw hd hzero hw',
    (record_size ..).trans (Nat.add_le_add_left (by simp only [globalFee];omega) _)⟩

#print axioms original_support
#print axioms degrees_exact
#print axioms original_column
end
end MF25.ChapterSix.PackedSupport
end

-- PackedShapes.lean
section
/-! BELLMAN support test: a pivot absent from the actual generator-degree list
must be below a genuine repeated generator degree in that same list. -/
namespace MF25.ChapterSix.PackedShapes
open Polynomial Submodule StructureCompetition.PencilSelection MF25.ChapterSix.PackedBudget MF25.ChapterSix.PackedSupport
open scoped Polynomial
noncomputable section
variable {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {s : Finset ℝ}
variable {p q : ℝ[X]} {a b z : ℕ}
def possible (G : List ℕ) (z : ℕ) : Prop :=
  z∈G ∨ ∃ i j : Fin G.length, i≠j ∧ G.get i=G.get j ∧ z<G.get i
instance (G : List ℕ) (z : ℕ) : Decidable (possible G z) := by unfold possible;infer_instance

theorem pivot_collision {L : List ℝ[X]} (hp : p ∈ hull ⊥ L) (hn : p≠0) :
    possible (L.map natDegree) p.natDegree := by
  classical
  let x := L.get
  have hspan : hull ⊥ L ≤ span ℝ (Set.range x) :=
    hull_le bot_le (fun f hf => subset_span (List.mem_iff_get.mp hf))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan hp)
  have atRow (d : ℕ) : ∑ i, c i * (x i).coeff d = p.coeff d := by
    rw [←hc,←lcoeff_apply,map_sum]
    simp only [lcoeff_apply,smul_eq_C_mul,coeff_C_mul]
  let A := Finset.univ.filter (fun i => c i≠0 ∧ x i≠0)
  have nz : ∃ i : Fin L.length, c i * (x i).coeff p.natDegree ≠ 0 := by
    by_contra! hh
    have hh' := Finset.sum_eq_zero (fun i (_ : i∈(Finset.univ : Finset (Fin L.length))) => hh i)
    rw [atRow,coeff_natDegree] at hh';exact (leadingCoeff_ne_zero.mpr hn) hh'
  obtain ⟨i₀,hi₀⟩ := nz
  have hc₀ : c i₀≠0 := left_ne_zero_of_mul hi₀
  have hx₀ : (x i₀).coeff p.natDegree≠0 := right_ne_zero_of_mul hi₀
  have hnot₀ : x i₀≠0 := by intro hh;rw [hh,coeff_zero] at hx₀;exact hx₀ rfl
  have h₀ : i₀∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc₀,hnot₀⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A (fun i => (x i).natDegree) ⟨i₀,h₀⟩
  have hm' := (Finset.mem_filter.mp hm).2
  have hbig := (le_natDegree_of_ne_zero hx₀).trans (hmax _ h₀)
  rcases hbig.eq_or_lt with eq|lt
  · exact Or.inl (List.mem_map.mpr ⟨x m,L.get_mem m,eq.symm⟩)
  have oth : ∃ i : Fin L.length, i≠m ∧ (x i).natDegree=(x m).natDegree := by
    by_contra! no
    have hsum : ∑ i, c i*(x i).coeff (x m).natDegree = c m*(x m).coeff (x m).natDegree := by
      apply Finset.sum_eq_single_of_mem m (Finset.mem_univ _)
      intro i _ him
      by_cases hci : c i=0
      · simp [hci]
      by_cases hxi : x i=0
      · simp [hxi]
      have hle := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hci,hxi⟩)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hle (no _ him)),mul_zero]
    rw [atRow,coeff_eq_zero_of_natDegree_lt lt,coeff_natDegree] at hsum
    exact (mul_ne_zero hm'.1 (leadingCoeff_ne_zero.mpr hm'.2)) hsum.symm
  obtain ⟨k,hkm,hkd⟩ := oth
  let lift (i : Fin L.length) : Fin (L.map natDegree).length := ⟨i.val, by simp⟩
  have lift_get (i : Fin L.length) : (L.map natDegree).get (lift i)=(x i).natDegree := by
    simp [List.get_eq_getElem,lift,x]
  refine Or.inr ⟨lift k,lift m,fun hh => hkm (Fin.ext (congrArg (fun m : Fin (L.map natDegree).length => m.val) hh)),?_,?_⟩
  · simpa only [lift_get] using hkd
  simpa only [lift_get,hkd] using lt

theorem history_pivot {l : GateWord} (hist : GateHistory l V) (H : GateRows V D e)
    (hp : GateInput V p) (hq : GateInput V q) (ha : p.natDegree=a) (hb : q.natDegree=b)
    (ho : b≤a) (hn : p*q∉V) (hz : (rowRemainder D e (p*q)).natDegree=z) :
    possible (degrees D a b) z := by
  obtain ⟨hw,hd,_,haug,_⟩ := H.new_column hn
  have hold := original_support (a:=a) (b:=b) hist H
  have hup := augment_le hold (new_product H hp hq ha hb ho)
  rw [haug] at hup
  have H' := pivot_collision (hup (new_mem V _)) hw.ne_zero
  rwa [degrees_exact H,hd,hz] at H'

#print axioms pivot_collision
#print axioms history_pivot
end
end MF25.ChapterSix.PackedShapes
end

-- MainBudget.lean
section
namespace MF25.ChapterSix.MainBudget
open Polynomial StructureCompetition.PencilSelection
open MF25.ChapterSix.ForcedHigh MF25.ChapterSix.LowColumns MF25.ChapterSix.PackedBudget
open MF25.ChapterSix.PackedSupport MF25.ChapterSix.PackedShapes
open scoped Polynomial
noncomputable section
def bounds (D : Finset ℕ) (a b z : ℕ) (cuts : List ℕ) : ℕ :=
  cuts.foldr (fun u n => min (packFee D a b z u) (min (globalFee D a b z u) n))
    (best D a b z z)
def charge (D : Finset ℕ) (a b z : ℕ) :=
  bounds D a b z (rowDegrees D a b ++ degrees D a b)
def total : GateWord → ℕ
  | [] => 0
  | (a,b,z)::l => total l+charge (gatePivots l) a b z
def legal : GateWord → Prop
  | [] => True
  | (a,b,z)::l => legal l ∧ possible (degrees (gatePivots l) a b) z

theorem exact_budget {l : GateWord} {V : Reg} (hist : GateHistory l V) :
    Funded V (gatePivots l) (total l) ∧ legal l := by
  induction hist with
  | start => exact ⟨funded_start,trivial⟩
  | @push l V p q a b z prev hp hq ha hb hn hm pay ih =>
    obtain ⟨⟨e,s,hg,hr,hk⟩,ihleg⟩ := ih
    obtain ⟨e',_,hg',_,_⟩ := pay
    have hrmem : rowRemainder (gatePivots l) e (p*q) ∈ augment V (p*q) :=
      (augment V (p*q)).sub_mem (new_mem V (p*q)) (old_mem (hg.proj_mem _))
    obtain ⟨hnz,hnd⟩ := hg.enter hn
    have hz := (Finset.mem_insert.mp (hg'.shape _ hrmem hnz)).resolve_right hnd
    obtain ⟨hw,hd,he,_,hs⟩ := hg.new_column hn
    rw [hz] at hs hd
    refine ⟨?_,ihleg,history_pivot prev hg hp hq ha hb hm.2.2.2.1 hn hz⟩
    let D := gatePivots l
    let w := reducedColumn D e (p*q)
    let ok (n : ℕ) := ∃ t : Finset ℝ, s⊆t ∧ Known t w ∧ t.card ≤ s.card+n
    have meet {a b : ℕ} (h₁ : ok a) (h₂ : ok b) : ok (min a b) := by
      rw [min_def];split <;> assumption
    have upper : ok (ForcedHigh.price D a b z) := by
      apply meet
      · obtain ⟨t,ht,hf,hc⟩ := charged_product hg hr hp hq ha hb hz.le
        exact ⟨t,ht,(hr.mono ht).pay_product hf,by simpa only [D,Nat.add_assoc] using hc⟩
      have hh := hr.pay_rows hg prev.program (show SameRow V a p from ⟨hp.mem,hp.monic,ha⟩)
        (show SameRow V b q from ⟨hq.mem,hq.monic,hb⟩) rfl hw hd he
      exact ⟨_,incl_record ..,hh,record_size ..⟩
    have lower (v : ℕ) (hv : v≤z) : ok (best D a b z v) := by
      induction v with
      | zero => exact upper
      | succ v ih =>
        exact meet (cut_column hg hr hp hq ha hb hz (by omega)) (ih (by omega))
    have all (cuts : List ℕ) : ok (bounds D a b z cuts) := by
      induction cuts with
      | nil => exact lower z le_rfl
      | cons u _ ih =>
        exact meet (pack_column hg hr hp hq ha hb hm.2.2.2.1 hn hz u)
          (meet (original_column prev hg hr hp hq ha hb hm.2.2.2.1 hn hz u) ih)
    obtain ⟨t,ht,hc,hc'⟩ := all (rowDegrees D a b ++ degrees D a b)
    exact ⟨_,t,hs,(hr.mono ht).with_column hc z, by
      change t.card ≤ total l + charge D a b z
      change t.card ≤ s.card + charge D a b z at hc'
      omega⟩


theorem ceiling {l : GateWord} {V : Reg} {a b z : ℕ} (hl : GateHistory l V)
    (hm : Move (gatePivots l) a b z) : charge (gatePivots l) a b z ≤ 2*l.length := by
  let D := gatePivots l
  have early (n : ℕ) : best D a b z n ≤ ForcedHigh.price D a b z := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (min_le_right ..).trans ih
  have cuts (v : List ℕ) : bounds D a b z v ≤ best D a b z z := by
    induction v with
    | nil => exact le_rfl
    | cons u ls ih => exact (min_le_right ..).trans ((min_le_right ..).trans ih)
  have h' := distinct_row_price D a b z
  have h₁ := hl.low_count hm.1 (hm.2.2.1.trans_le hm.2.2.2.1)
  have h₂ := hl.low_count hm.2.1 hm.2.2.1
  change (lowInputs D a).card≤l.length at h₁
  change (lowInputs D b).card≤l.length at h₂
  exact (cuts _).trans ((early _).trans ((min_le_left ..).trans (by omega)))

def room (l : GateWord) (r : ℕ) : Prop :=
  56 ≤ gateHeight (gatePivots l) * 2^r ∧ l.length^2 ≤ total l + l.length + 9

theorem prefix_budget {l : GateWord} {V : Reg} {a b z rem : ℕ} (h : GateHistory l V)
    (hm : Move (gatePivots l) a b z) (hnext : room ((a,b,z)::l) rem) : room l (rem+1) := by
  obtain ⟨hd,hk⟩ := hnext
  rw [gatePivots] at hd
  rw [total,List.length_cons,add_sq] at hk
  refine ⟨?_,by have := ceiling h hm;omega⟩
  rw [pow_succ',←mul_assoc];exact hd.trans (Nat.mul_le_mul_right _ hm.doubles)

theorem original_eight {V : Reg} {p : ℝ[X]} (H : Program initial 8 V) (hp : p∈V)
    (hd : p.natDegree=56) (hi : AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val)) :
    ∃ a b z l, GateHistory ((a,b,z)::l) V ∧ l.length=7 ∧ z≤56 ∧
      legal ((a,b,z)::l) ∧ room ((a,b,z)::l) 0 ∧ 56∈gatePivots ((a,b,z)::l) ∧
      57≤total ((a,b,z)::l)+((gatePivots ((a,b,z)::l)).filter (fun i => i≤56)).card := by
  obtain ⟨a,b,z,l,hh,hlen,hz,_,_,_⟩ := RealHistory.original_program_history56 H hp hd hi
  obtain ⟨hf,hl⟩ := exact_budget hh
  obtain ⟨h₁,h₂⟩ := RealHistory.actual_end_test hf hp hd (by decide) hi
  refine ⟨a,b,z,l,hh,hlen,hz,hl,?_,h₁,h₂⟩
  constructor
  · rw [pow_zero,mul_one]
    exact Finset.le_sup (f:=id) h₁
  have hc := Finset.card_filter_le (gatePivots ((a,b,z)::l)) (fun i => i≤56)
  rw [hh.card,List.length_cons,hlen] at hc
  rw [List.length_cons,hlen]
  omega

#print axioms exact_budget
#print axioms prefix_budget
#print axioms original_eight
end
end MF25.ChapterSix.MainBudget
end
