import HighLowBudget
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
