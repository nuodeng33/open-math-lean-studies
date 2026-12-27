module

public import RankCompetition.NR01.GaleTenContact

/-!
# Expanding directions force a consecutive packet
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

open Forty RankCompetition.NR01.Transfer

variable (C : Scene 40) {P : C.Cell} {i j k l r t m : Label} {I : Face} {a b : Fin 40}

def Expanding (P : C.Cell) := ∀ k ∈ P.T, ∀ w, C.Axis P k w → C.p.mass w ≤ 0

theorem contact_mass (h : C.Ready P) (ht : C.touching P I) (hs : I ⊆ P.L)
    (hk : k ∈ P.T) (hf : C.Within P I k) {w : Ambient} (hw : C.Axis P k w) :
    C.p.mass w ≤ 0 := by
  obtain ⟨i,hi,j,hj,he⟩ := ht
  have hn : i ≠ j := by
    obtain ⟨_,_,_,hne,_⟩ := C.side_ends he
    exact fun e => hne (congrArg (C.src P) e)
  exact C.expansion h (hs hi) (hs hj) hk hw (C.launch h (hs hi) hk (hf _ hi))
    (C.launch h (hs hj) hk (hf _ hj)) (C.dst_ne (hs hi) (hs hj) hk hn (hf _ hi) (hf _ hj)) he

theorem gap_gain (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    {w : Ambient} (hw : C.Axis P k w) (hm : C.p.mass w ≤ 0) (ha : C.Emits P i k a)
    (hv : C.out P j k ∈ C.marked) :
    gap (C.src P j) (C.src P i) < gap (C.src P j) a :=
  farther (C.reverse_inward h hi hj hk hw hm ha hv)

theorem cannot_isolate (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j)
    (hu : C.Reliable P j)
    (hg : ∀ a, nextTo (C.src P i) a → a ∉ C.indices P →
      ∀ k ∈ P.T, C.Emits P i k a → ∀ w, C.Axis P k w → C.p.mass w ≤ 0) :
    ∃ l ∈ P.L, nextTo (C.src P i) (C.src P l) := by
  by_contra! ht
  have down (x : Fin 40) (hx : nextTo (C.src P i) x) :
      score (root (C.src P j)) (root x) < score (root (C.src P j)) (root (C.src P i)) := by
    have he : x ∉ C.indices P := by
      intro hm
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hm
      exact ht l hl hx
    obtain ⟨k,hk,ha⟩ := C.leaves h hi hx he
    obtain ⟨w,hw⟩ := C.axis h hk
    exact C.reverse_inward h hi hj hk hw (hg x hx he k hk ha w hw) ha (hu k hk)
  have h₁ := down _ (.inl rfl)
  have h₂ := down _ (.inr (sub_add_cancel _ _).symm)
  have hn := C.src_ne h hi hj hne
  rcases choose_nearer (by decide : 0 < 40) (is_root _) (is_root _) ((root_inj _).ne hn) with he|he
  · rw [← Cubic.step] at he
    exact h₁.not_ge he
  rw [← Cubic.step,opposite_steps,score_rev (root (C.src P i)) (root (C.src P j))] at he
  exact h₂.not_ge he

theorem expanding_joined (h : C.Ready P) (hi : i ∈ P.L) (hf : C.FullAt P i)
    (hu : C.Expanding P) : C.Joined P := by
  obtain ⟨j,hj,_,_,hij,_⟩ := C.other_two hi
  obtain ⟨l,hl,hside⟩ := C.cannot_isolate h hi hj hij (hf j hj hij) (fun _ _ _ k hk _ => hu k hk)
  have hex : ∃ d : Fin 40, (d = 1 ∨ d = -1) ∧ C.src P i + d ∈ C.indices P := by
    rcases hside with he|he
    · exact ⟨1,.inl rfl,he ▸ C.inside hl⟩
    exact ⟨-1,.inr rfl,by rw [he,add_assoc,add_neg_cancel,add_zero];exact C.inside hl⟩
  obtain ⟨d,hd,he⟩ := hex
  have decrease (a b : Fin 40) (ha : C.End P d a) (hb : C.End P d b) :
      score (root b) (root (a+d)) < score (root b) (root a) := by
    obtain ⟨u,hu',rfl⟩ := mem_image.mp ha.1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb.1
    have hs : nextTo (C.src P u) (C.src P u+d) := by
      rcases hd with e|e
      · exact .inl (by rw [e])
      exact .inr (by rw [e,add_assoc,neg_add_cancel,add_zero])
    have hiv : i ≠ v := by
      rintro rfl
      exact hb.2 he
    obtain ⟨k,hk,hak⟩ := C.leaves h hu' hs ha.2
    obtain ⟨w,hw⟩ := C.axis h hk
    exact C.reverse_inward h hu' hv hk hw (hu k hk w hw) hak (hf v hv hiv k hk)
  apply C.joined_of_unique h d hd
  intro a b ha hb
  by_contra e
  exact two_steps a b d e hd (decrease _ _ ha hb) (decrease _ _ hb ha)

theorem joined_four (h : C.Ready P) (hi : i ∈ P.L) (hf : C.FullAt P i)
    (ht : P.L.card = 4) : C.Joined P := by
  have he := C.contact_four h hi hf ht
  exact C.expanding_joined h hi hf fun k hk _ hw =>
    C.contact_mass h he (erase_subset _ _) hk
      (fun j hj => hf j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm k hk) hw

theorem clean_joined (h : C.Ready P) (hc : C.Clean P) (ht : P.L.card = 3) :
    C.Joined P := by
  obtain ⟨i,hi⟩ := card_pos.mp ((by decide : 0 < 3).trans_le P.three)
  have hf : C.FullAt P i := fun _ hj _ k hk => hc k hk _ hj
  have he := C.contact_three h hi hf ht
  exact C.expanding_joined h hi hf fun k hk _ hw =>
    C.contact_mass h he (Subset.refl _) hk (hc k hk) hw

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

open Forty RankCompetition.NR01.Transfer

variable (C : Scene 40) {P : C.Cell} {i j k l r t m : Label} {I : Face} {a b : Fin 40}

theorem start_gap (h : C.Ready P) : ∃ a ∈ C.indices P, a-1 ∉ C.indices P := by
  obtain ⟨i,hi⟩ := card_pos.mp ((by decide : 0 < 3).trans_le P.three)
  obtain ⟨a,⟨ha,he⟩,_⟩ := C.reaches_end h (-1) (Or.inr rfl) (fun _ => True)
    (fun _ _ _ _ _ => Iff.rfl) (C.inside hi)
  exact ⟨a,ha,by rwa [sub_eq_add_neg]⟩

theorem prefix_cut (h : C.Joined P) (D : Chart) (hz : ∃ a ∈ C.indices P, D a = 0)
    (hf : ∀ a ∈ C.indices P, D a ≠ 39) (t : ℕ) (ht : ∀ a ∈ C.indices P, (D a).val ≠ t)
    (ht₀ : 0 < t) : ∀ a ∈ C.indices P, (D a).val < t := by
  obtain ⟨a,ha,he⟩ := hz
  have hc (u : Fin 40) (hu : u ∈ C.indices P) (v : Fin 40) (hv : v ∈ C.indices P)
      (hstep : nextTo u v) : ((D u).val < t ↔ (D v).val < t) := by
    have he₁ := hf u hu
    have he₂ := hf v hv
    have hh₁ := ht u hu
    have hh₂ := ht v hv
    have step {u v : Fin 40} (h : u ≠ 39) (he : v = u+1) : v.val = u.val+1 := by
      rw [he,Fin.val_add,show (1:Fin 40).val=1 by rfl]
      have hh : u.val ≠ 39 := fun hw => h (Fin.ext hw)
      omega
    rcases (D.side _ _).mpr hstep with e|e
    · have := step he₁ e
      omega
    have := step he₂ e
    omega
  exact fun b hb => (h (fun u => (D u).val<t) hc a ha b hb).mp (by rw [he];exact ht₀)

theorem prefix_shape (h : C.Ready P) (hc : C.Joined P) :
    ∃ D : Chart, (P.L.image fun i => (D (C.src P i)).val) = range P.L.card := by
  obtain ⟨a,ha,hg⟩ := C.start_gap h
  let D : Chart := ⟨a,false⟩
  have hz : D a = 0 := D.zero
  have hf (u : Fin 40) (hu : u ∈ C.indices P) : D u ≠ 39 := by
    intro e
    have he : D (a-1) = 39 := by
      change a-1-a=(39 : Fin 40)
      rw [show a-1-a= -(1:Fin 40) by abel]
      decide
    exact hg ((D.inj (e.trans he.symm)) ▸ hu)
  let A := P.L.image (fun i => (D (C.src P i)).val)
  have hsize : A.card = P.L.card :=
    card_image_of_injOn fun _ hi _ hj e => C.src_inj h hi hj (D.inj (Fin.ext e))
  refine ⟨D,Eq.symm (eq_of_subset_of_card_le ?_ (by rw [card_range];exact hsize.le))⟩
  intro t ht
  by_contra he
  have nt (u : Fin 40) (hu : u ∈ C.indices P) : (D u).val ≠ t := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact fun e => he (mem_image.mpr ⟨i,hi,e⟩)
  have nh : 0 < t := by
    have := nt a ha
    rw [hz,Fin.val_zero] at this
    omega
  have hl := C.prefix_cut hc D ⟨a,ha,hz⟩ hf t nt nh
  have hs : A ⊆ range t := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hl _ (C.inside hi))
  have hh := card_le_card hs
  rw [card_range,hsize] at hh
  exact hh.not_gt (mem_range.mp ht)

end Scene

end RankCompetition.NR01.Odd.Ten
