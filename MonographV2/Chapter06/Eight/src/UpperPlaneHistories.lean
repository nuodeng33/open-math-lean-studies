import WordSemialgebraic
/-! EIGHT-FLAGS, the other two-plane loss: after the octic, degrees 16 and 12
span a plane in the old square. Its twelve-dimensional ambient has only five
free rows per added pivot, counted jointly. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096
private def D0 : Finset ℕ := {0,1,2,4,8}
private def T16 : Finset ℕ := insert 16 (insert 12 (insert 10 (insert 9 (insert 8 (Finset.range 7)))))
private def P16 (e : ℕ → ℝ[X]) : Reg :=
  augment (augment (augment (augment (augment (belowRow 6) (e 8)) (e 8*e 1))
    (e 8*e 2)) (e 8*e 4)) (e 8*e 8)
private def HasRows (s : Finset ℝ) (V : Reg) (D : Finset ℕ) :=
  ∃ e, GateRows V D e ∧ Recorded s D e
private theorem addAbove {s V D p z} (h : HasRows s V D) (hp : Known s p)
    (hm : p.Monic) (hd : p.natDegree=z) (hz : ∀ i∈D, i<z) (hz0 : 0<z) :
    HasRows s (augment V p) (insert z D) := by
  obtain ⟨e,hg,hr⟩ := h
  have hn : p∉V := fun hv => by have hd' := hg.shape p hv hm.ne_zero; rw [hd] at hd'; exact (Nat.lt_irrefl z) (hz _ hd')
  have hh : (rowProjection D e p).natDegree < z :=
    lt_of_le_of_lt (b := z-1)
      (natDegree_sum_le_of_forall_le _ _ (fun i hi => (natDegree_C_mul_le ..).trans ((hg.bound i hi).trans (by have := hz i hi; omega)))) (by omega)
  have he : (rowRemainder D e p).natDegree=z := by
    rw [rowRemainder,natDegree_sub_eq_left_of_natDegree_lt (hh.trans_eq hd.symm),hd]
  obtain ⟨_,_,_,_,hg'⟩ := hg.new_column hn
  exact he ▸ ⟨_,hg',hr.with_column (hr.pay_product hp) _⟩

private theorem baseRows6 (s : Finset ℝ) : HasRows s (belowRow 6) (Finset.range 7) := by
  refine ⟨fun i => X^i,⟨?_,?_,?_,?_⟩,fun i _ => known_X_pow _ i⟩
  · intro p hp _;exact Finset.mem_range.mpr (Nat.lt_succ_of_le (below_iff.mp hp))
  · intro i hi;apply below_iff.mpr; rw [natDegree_X_pow];exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · exact fun i _ => (natDegree_X_pow ..).le
  · intro i _ j _;simp only [coeff_X_pow,eq_comm]

private theorem ambient_rows {s V e} (hg : GateRows V D0 e) (hr : Recorded s D0 e) :
    HasRows s (P16 e) T16 := by
  have mk (i : ℕ) (hi : i∈D0) := hg.column hi
  have d1 := mk 1 (by decide)
  have d2 := mk 2 (by decide)
  have d4 := mk 4 (by decide)
  have d8 := mk 8 (by decide)
  have kn (i : ℕ) (hi : i∈D0) := hr i hi
  have k8 := kn 8 (by decide)
  have h8 := addAbove (baseRows6 s) k8 d8.normal d8.degree (by decide) (by decide)
  have deg (i : ℕ) (hi : i∈D0) : (e 8*e i).natDegree=8+i := by
    rw [d8.normal.natDegree_mul (mk i hi).normal,d8.degree,(mk i hi).degree]
  have h9 := addAbove h8 (k8.mul (kn 1 (by decide))) (d8.normal.mul d1.normal) (deg 1 (by decide)) (by decide) (by decide)
  have h10 := addAbove h9 (k8.mul (kn 2 (by decide))) (d8.normal.mul d2.normal) (deg 2 (by decide)) (by decide) (by decide)
  have h12 := addAbove h10 (k8.mul (kn 4 (by decide))) (d8.normal.mul d4.normal) (deg 4 (by decide)) (by decide) (by decide)
  exact addAbove h12 (k8.mul k8) (d8.normal.mul d8.normal) (deg 8 (by decide)) (by decide) (by decide)
private theorem low_in (e : ℕ → ℝ[X]) {v : ℝ[X]} (hd : v.natDegree≤6) : v∈P16 e :=
  old_mem (old_mem (old_mem (old_mem (old_mem (below_iff.mpr hd)))))

private theorem col8_in (e : ℕ → ℝ[X]) : e 8∈P16 e :=
  old_mem (old_mem (old_mem (old_mem (new_mem _ _))))

private theorem sourceQuartics {V} (h : GateHistory e8s V) :
    ∃ f g : ℝ[X], SameRow V 4 f ∧ SameRow V 4 g ∧ SameRow V 8 (f*g) := by
  cases h with
  | push _ hf hg ha hb _ _ _ =>
    exact ⟨_,_,⟨old_mem hf.mem,hf.monic,ha⟩,⟨old_mem hg.mem,hg.monic,hb⟩,
      ⟨new_mem _ _,hf.monic.mul hg.monic,by rw [hf.monic.natDegree_mul hg.monic,ha,hb]⟩⟩

private theorem square4_in {V e} (hh : GateHistory e8s V) (hg : GateRows V D0 e) :
    e 4 * e 4 ∈ P16 e := by
  obtain ⟨f,g,hf,hg',hfg⟩ := sourceQuartics hh
  have h4 := hg.column (by decide : 4∈D0)
  have h8 := hg.column (by decide : 8∈D0)
  have df : (e 4-f).natDegree ≤ 2 := (h4.difference hf hg).trans_eq (by decide)
  have dg : (e 4-g).natDegree ≤ 2 := (h4.difference hg' hg).trans_eq (by decide)
  have dfg : (f*g-e 8).natDegree ≤ 4 := (hfg.difference h8 hg).trans_eq (by decide)
  have a : ((e 4-f)*e 4).natDegree ≤ 6 := natDegree_mul_le.trans (Nat.add_le_add df h4.degree.le)
  have b : (f*(e 4-g)).natDegree ≤ 6 := natDegree_mul_le.trans (Nat.add_le_add hf.degree.le dg)
  have hc : ((e 4-f)*e 4+f*(e 4-g)+(f*g-e 8))+e 8 ∈ P16 e :=
    (P16 e).add_mem (low_in _ ((natDegree_add_le ..).trans
      (max_le ((natDegree_add_le ..).trans (max_le a b)) (dfg.trans (by decide))))) (col8_in _)
  convert hc using 1; ring

private theorem ambient_products {V e} (hh : GateHistory e8s V) (hg : GateRows V D0 e)
    {p q : ℝ[X]} (hp : p∈V) (hq : q∈V) : p*q∈P16 e := by
  have zero_col : e 0 = 1 := by
    rw [eq_C_of_natDegree_eq_zero (hg.degree (by decide : 0∈D0)),hg.top (by decide : 0∈D0),map_one]
  have pair (i j : ℕ) (hi : i∈D0) (hj : j∈D0) : e i*e j ∈ P16 e := by
    wlog hij : i≤j generalizing i j
    · rw [mul_comm]; exact this j i hj hi (by omega)
    by_cases h : i+j≤6
    · exact low_in _ (natDegree_mul_le.trans ((Nat.add_le_add (hg.bound i hi) (hg.bound j hj)).trans h))
    have hl : (i=4 ∧ j=4) ∨ (j=8 ∧ (i=0 ∨ i=1 ∨ i=2 ∨ i=4 ∨ i=8)) := by
      simp only [D0,Finset.mem_insert,Finset.mem_singleton] at hi hj; omega
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,hs⟩
    · exact square4_in hh hg
    rw [mul_comm]
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · simpa only [zero_col,mul_one] using col8_in e
    · exact old_mem (old_mem (old_mem (new_mem _ _)))
    · exact old_mem (old_mem (new_mem _ _))
    · exact old_mem (new_mem _ _)
    · exact new_mem _ _
  rw [←hg.reconstruct hp,←hg.reconstruct hq]
  unfold rowProjection
  rw [Finset.sum_mul]
  refine (P16 e).sum_mem fun i hi => ?_
  rw [Finset.mul_sum]
  refine (P16 e).sum_mem fun j hj => ?_
  have hmul := mul_C_mem (V := P16 e) (p.coeff i * q.coeff j) (pair i j hi hj)
  rw [map_mul] at hmul
  convert hmul using 1; ring
private def d16 : Finset ℕ := insert 16 D0
private def d12 : Finset ℕ := insert 12 d16
def upperPlane (b : ℕ) : GateWord := (8,b,12)::(8,8,16)::e8s
private theorem pr0 : gatePivots e8s=D0 := by decide
private theorem pr16 : gatePivots ((8,8,16)::e8s)=d16 := by exact congrArg (insert 16) pr0
private theorem pr12 (b : ℕ) : gatePivots (upperPlane b)=d12 := by exact congrArg (insert 12) pr16
private def extraRows : Finset ℕ := {3,5,6,9,10}

private theorem upper_witness {W b} (h : GateHistory (upperPlane b) W) :
    ∃ (V : Reg) (e : ℕ→ℝ[X]) (s : Finset ℝ),
      GateRows V D0 e ∧ Recorded s D0 e ∧ s.card≤4 ∧ W≤P16 e ∧
        ∀ p∈W, p.natDegree≤8 → p∈V := by
  cases h with
  | @push _ U f₂ g₂ _ _ _ hU hf₂ hg₂ hdf₂ hdg₂ _ m₂ fund₂ =>
    cases hU with
    | @push _ V f₁ g₁ _ _ _ hV hf₁ hg₁ _ _ _ _ fund₁ =>
      obtain ⟨e,s,rows0,rec0,size0⟩ := hV.funded
      rw [pr0] at rows0 rec0
      have hc : gateSpent e8s=4 := by decide
      rw [hc] at size0
      obtain ⟨u,_,ru,_,_⟩ := fund₁
      obtain ⟨v,_,rv,_,_⟩ := fund₂
      let U := augment V (f₁*g₁)
      rw [pr16] at ru
      change GateRows U d16 u at ru
      rw [show gatePivots ((8,b,12)::(8,8,16)::e8s)=d12 from pr12 b] at rv
      change GateRows (augment U (f₂*g₂)) d12 v at rv
      have fromU (p : ℝ[X]) (hp : p∈U) (hd : p.natDegree<16) : p∈V :=
        (pivot_slice_stable rows0 ru le_sup_left hd).mp hp
      have fromW (p : ℝ[X]) (hp : p∈augment U (f₂*g₂)) (hd : p.natDegree<12) : p∈U :=
        (pivot_slice_stable ru rv le_sup_left hd).mp hp
      have hlow : V≤P16 e := by
        intro p hp
        simpa only [mul_one] using ambient_products hV rows0 hp (program_contains hV.program initial_one)
      have hmid : U≤P16 e := augment_le hlow (ambient_products hV rows0 hf₁.mem hg₁.mem)
      have hh₂ := ambient_products hV rows0
        (fromU f₂ hf₂.mem (by omega)) (fromU g₂ hg₂.mem (by have := m₂.2.2.2.1; omega))
      exact ⟨V,e,s,rows0,rec0,size0,augment_le hmid hh₂,
        fun p hp hd => fromU p (fromW p hp (by omega)) (by omega)⟩

theorem upper_plane_funding {W b} (history : GateHistory (upperPlane b) W) :
    Funded W (gatePivots (upperPlane b)) 14 := by
  obtain ⟨V,e,s,hg,hr,hs,hsub,hlow⟩ := upper_witness history
  obtain ⟨f,_,gh,_,_⟩ := history.funded
  rw [pr12] at gh ⊢
  obtain ⟨w,rows,rec⟩ := ambient_rows hg hr
  let t₁ := recordRows s extraRows (f 12)
  let t := recordRows t₁ extraRows (f 16)
  have hk : ∀ j∈s, j∈t := (incl_record ..).trans (incl_record ..)
  have hcardE : extraRows.card=5 := by decide
  have hsize₁ : t₁.card ≤9 := (record_size ..).trans (by omega)
  have hsize : t.card ≤14 := (record_size ..).trans (by omega)
  refine ⟨f,t,gh,?_,hsize⟩
  intro i hi
  have diag (j : ℕ) (hj : j∈d12) : (f i).coeff j ∈ scalars t := by
    rw [gh.diagonal i hi j hj]
    split <;> simp
  by_cases hLo : i≤8
  · apply (hr.mono hk).recover hg (hlow _ (gh.stored i hi) ((gh.bound i hi).trans hLo))
    intro j hj
    exact diag j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
  apply (rec.mono hk).recover rows (hsub (gh.stored i hi))
  intro j hj
  by_cases h : j∈d12
  · exact diag _ h
  have he : T16 \ d12 = extraRows := by decide
  have hj' : j∈extraRows := he ▸ Finset.mem_sdiff.mpr ⟨hj,h⟩
  have hbig : i=12 ∨ i=16 := by
    simp only [d12,d16,D0,Finset.mem_insert,Finset.mem_singleton] at hi; omega
  rcases hbig with rfl|rfl
  · exact (scalars_mono (incl_record t₁ extraRows (f 16))) (record_known s (f 12) hj')
  exact record_known t₁ (f 16) hj'
def tail15 : GateWord := [(28,28,56),(16,16,28),(16,16,32)]
def tail19 : GateWord := [(32,24,56),(16,16,24),(16,16,32)]
def tail26 : GateWord := [(28,28,56),(16,12,24),(16,12,28)]
def upperResolved : Finset GateWord := {tail15++upperPlane 8,tail15++upperPlane 4,
  tail26++upperPlane 8,tail26++upperPlane 4}
def wordUnion56 (S : Finset GateWord) : Set (VectorAt 56) :=
  {x | ∃ l∈S, word56 l x}

theorem finite_history_family_thin (S : Finset GateWord)
    (hloss : ∀ l ∈ S, ∀ V, GateHistory l V → ∀ p∈V, p.natDegree=56 →
      ¬AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val)) : Thin (wordUnion56 S) := by
  have hs (l : GateWord) : Semi (word56 l) :=
    (make_rows 56).zero.neg.and (history_semialgebraic l make_rows make_short)
  apply thin_of_dependent
  · exact ((Semi.all_finset S (p := fun l x => ¬word56 l x) fun l _ => (hs l).neg).neg).congr
      fun x => by
        classical
        simp [wordUnion56]
  rintro x ⟨l,hl,ht,V,hh,hp⟩
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (make_height x) ht
  have h := hloss l hl V hh (make x) hp hd
  exact (show (fun i : Fin 57 => (make x).coeff i.val) = x from funext (make_get x)) ▸ h

theorem upper_four_no_independent {l : GateWord} (hl : l ∈ upperResolved) {V : Reg}
    (hg : GateHistory l V) {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val) := by
  intro hi
  have H (s : GateWord) (b : ℕ) (h : GateHistory (s++upperPlane b) V)
      (loss : 14+suffixCharge s (upperPlane b) + ((gatePivots (s++upperPlane b)).filter (fun i=>i≤56)).card < 57) : False := by
    have hf := continue_funding s (upperPlane b) (k:=14) (fun _ h=>upper_plane_funding h) h
    exact (not_le.mpr loss) (actual_end_test hf hp hd (by decide) hi).2
  simp only [upperResolved,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl <;> exact H _ _ hg (by decide +kernel)

/-- The four upper-plane paths #15,#16,#26,#27 are absent from dominant
histories, even after arbitrary real specializations and limits. -/
theorem upper_four_closure_thin : Thin (wordUnion56 upperResolved) :=
  finite_history_family_thin upperResolved fun _ hl _ hh _ hp hd => upper_four_no_independent hl hh hp hd

#print axioms upper_plane_funding
#print axioms finite_history_family_thin
#print axioms upper_four_no_independent
#print axioms upper_four_closure_thin
end
end MF25.ChapterSix.RealHistory
