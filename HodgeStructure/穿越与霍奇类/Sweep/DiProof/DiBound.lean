import DiHalf

/-! Short selections from 2b−1 available unit weights yield at
least 2b distinct sums up to reflection. -/
namespace DiBound
open Finset DiFlow DiHalf
variable {n : ℕ} {I : Type*} {F : Finset I} {w : I → ZMod n}

def freq (w : I → ZMod n) (F : Finset I) (u : ZMod n) : Finset I :=
  F.filter (fun i => w i = u)

theorem part (w : I → ZMod n) (F : Finset I) {u v : ZMod n} (hne : u ≠ v) :
    (freq w F u).card + (freq w F v).card ≤ F.card := by
  classical
  have ds : Disjoint (freq w F u) (freq w F v) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  rw [← card_union_of_disjoint ds]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem takePair {r : ℕ} (len : F.card = 2*(r+1)+1)
    (h : ∀ u, (freq w F u).card ≤ r+2) :
    ∃ i ∈ F, ∃ j ∈ F, w i ≠ w j ∧ ∃ A ⊆ F, i ∉ A ∧ j ∉ A ∧
      A.card = 2*r+1 ∧ ∀ u, (freq w A u).card ≤ r+1 := by
  classical
  have fp : F.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,hmax⟩ := exists_max_image F (fun j => (freq w F (w j)).card) fp
  have small := h (w i)
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
    (s:=freq w F (w i)) (t:=F) (by omega)
  have ne : w i ≠ w j := fun e => hj' (mem_filter.mpr ⟨hj,e.symm⟩)
  have jmem : j ∈ F.erase i := mem_erase.mpr ⟨fun e => ne (congrArg w e.symm),hj⟩
  let A := (F.erase i).erase j
  have sub : A ⊆ F := (erase_subset _ _).trans (erase_subset _ _)
  have ni : i ∉ A := fun hi => notMem_erase i F (erase_subset _ _ hi)
  have nj : j ∉ A := notMem_erase _ _
  refine ⟨i,hi,j,hj,ne,A,sub,ni,nj,?_,?_⟩
  · unfold A
    rw [card_erase_of_mem jmem,card_erase_of_mem hi]
    omega
  · intro u
    have q : freq w A u ⊆ freq w F u := by
      intro x hx
      exact mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    by_cases he : u = w i
    · have lt : freq w A u ⊂ freq w F u :=
        (ssubset_iff_of_subset q).mpr ⟨i,mem_filter.mpr ⟨hi,he.symm⟩,
          fun hi => ni (mem_filter.mp hi).1⟩
      have hlt := card_lt_card lt
      have := h u
      omega
    · have hc := card_le_card q
      have hp := part w F he
      by_contra! bad
      obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (freq w F u).card by omega)
      obtain ⟨kf,hv⟩ := mem_filter.mp hk
      have hr := hmax k kf
      rw [hv] at hr
      omega

variable [NeZero n]

theorem paired (w : I → ZMod n) (F : Finset I) (r : ℕ)
    (hu : ∀ i ∈ F, IsUnit (w i)) (size : F.card = 2*r+1)
    (hd : 2*r+2 ≤ n) (cap : ∀ u, (freq w F u).card ≤ r+1) :
    2*r+2 ≤ (lim w F (r+1)).card := by
  classical
  induction r generalizing F with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < F.card by omega)
    have h0 : (0 : ZMod n) ∈ lim w F 1 :=
      memLim.mpr ⟨∅,empty_subset _,by simp,sum_empty⟩
    have h1 : w i ∈ lim w F 1 :=
      memLim.mpr ⟨{i},singleton_subset_iff.mpr hi,by simp,by simp⟩
    have he : (0 : ZMod n) ≠ w i := by
      intro e
      have hh := eqCoord (i:=1) (j:=0) (hu i hi) (by omega) (by omega)
        (by simpa using e.symm)
      omega
    exact one_lt_card.mpr ⟨0,h0,w i,h1,he⟩
  | succ r ih =>
    obtain ⟨i,hi,j,hj,ne,A,sub,ni,nj,sz,ca⟩ := takePair size cap
    have hc := ih A (fun x hx => hu x (sub hx)) sz (by omega) ca
    have ha := seedL w A (r+1)
    have hsub := monoL w sub (show r+1 ≤ r+1+1 by omega)
    have shi := shiftL ni hi sub w (r+1)
    have shj := shiftL nj hj sub w (r+1)
    by_cases h : (lim w A (r+1)).card+2 ≤ n
    · have hh := twoStep ha (hu _ hi) (hu _ hj) ne hsub shi shj h
      omega
    · by_cases h' : (lim w A (r+1)).card < n
      · have hh := oneStep ha (hu _ hi) hsub shi h'
        omega
      · have hh := card_le_card hsub
        omega

def sym (S : Finset (ZMod n)) := S ∪ S.image Neg.neg

omit [NeZero n] in
theorem manyCopies (w : I → ZMod n) (F : Finset I) {b : ℕ} {u : ZMod n}
    (heavy : b ≤ (freq w F u).card) {a : ℕ} (ha : a ≤ b) :
    (a : ZMod n) * u ∈ lim w F b := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (ha.trans heavy)
  refine memLim.mpr ⟨T,ht.trans (filter_subset _ _),hc.le.trans ha,?_⟩
  rw [sum_congr (g:=fun _ => u) rfl (fun i hi => (mem_filter.mp (ht hi)).2),
    sum_const,nsmul_eq_mul,hc]

omit [NeZero n] in
theorem large (w : I → ZMod n) (F : Finset I) {b : ℕ} {u : ZMod n}
    (heavy : b ≤ (freq w F u).card) (hu : IsUnit u) (hb : 2*b ≤ n) :
    2*b ≤ (sym (lim w F b)).card := by
  let f : ℕ → ZMod n := fun i => i * u - b * u
  rw [← card_range (2*b)]
  apply card_le_card_of_injOn f
  · intro i hi
    have hi' := mem_range.mp hi
    change f i ∈ sym (lim w F b)
    by_cases h : b ≤ i
    · have hs := manyCopies w F heavy (show i-b ≤ b by omega)
      rw [Nat.cast_sub h,sub_mul] at hs
      exact mem_union_left _ hs
    · have hbi : i ≤ b := by omega
      have hs := manyCopies w F heavy (show b-i ≤ b by omega)
      rw [Nat.cast_sub hbi,sub_mul] at hs
      exact mem_union_right _ (mem_image.mpr ⟨_,hs,by simp [f]⟩)
  · intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    exact eqCoord hu (i:=i) (j:=j) (by omega) (by omega) (sub_left_inj.mp eq)

theorem short (w : I → ZMod n) (F : Finset I) {b : ℕ}
    (hu : ∀ i ∈ F, IsUnit (w i)) (hd : 2*b ≤ n)
    (bp : 1 ≤ b) (size : 2*b-1 ≤ F.card) :
    2*b ≤ (sym (lim w F b)).card := by
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq size
  by_cases h : ∃ u, b ≤ (freq w A u).card
  · obtain ⟨u,hh⟩ := h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (freq w A u).card by omega)
    have unit : IsUnit u := (mem_filter.mp hi).2 ▸ hu i (sub (mem_filter.mp hi).1)
    have hf : freq w A u ⊆ freq w F u := fun i hi =>
      mem_filter.mpr ⟨sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    exact large w F (hh.trans (card_le_card hf)) unit hd
  · push Not at h
    have hp := paired w A (b-1) (fun i hi => hu i (sub hi)) (by omega)
      (by omega) (fun u => by have := h u; omega)
    rw [show b-1+1=b by omega] at hp
    have inc : lim w A b ⊆ sym (lim w F b) :=
      fun i hi => mem_union_left _ (monoL w sub le_rfl hi)
    have hh := card_le_card inc
    omega

end DiBound
