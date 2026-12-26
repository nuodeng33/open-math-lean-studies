import PackedBudget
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
