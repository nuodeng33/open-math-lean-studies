module

public import RankCompetition.NR01.GaleTenSector

/-!
# Recovering the two outside side positions of a three-packet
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

variable {D : Chart}

def Reaches (P : C.Cell) (i : Label) (D : Chart) (a : ℕ) : Prop :=
  ∃ k ∈ P.T, C.Complete P k ∧ (D (C.dst P i k)).val = a

structure Dock (C : Scene 40) (P : C.Cell) (i j l : Label) (D : Chart) : Prop where
  layout : C.Layout P i j l D
  kind : (D (C.src P l)).val = 2 ∨ (4 ≤ (D (C.src P l)).val ∧
    ∃ k ∈ P.T, C.out P i k ∉ C.marked)
  ends : (D (C.src P l)).val ≠ 2 ∨ C.Clean P →
    C.Reaches P i D 39 ∧ C.Reaches P l D ((D (C.src P l)).val+1)

theorem reach_outside (h : C.Ready P) (hc : C.Clean P) (v : C.Layout P i j l D) :
    C.Reaches P i D 39 ∧ C.Reaches P l D ((D (C.src P l)).val+1) := by
  let p := D (C.src P l)
  have hp : 2 ≤ p.val := v.lower
  have hh : p.val ≤ 19 := v.upper
  have he : (p+1).val = p.val+1 := lower_bound _ (by omega)
  have left : (39 : Fin 40) ≠ p := fun e => by
    have := congrArg Fin.val e
    change 39 = p.val at this
    omega
  have right : p+1 ≠ 0 ∧ p+1 ≠ 1 := by
    have h₁ : (1:Fin 40).val = 1 := rfl
    omega
  obtain ⟨k,hk,_,ha,h₁,_⟩ := C.launch_chart h D v.hi
    (a:=39) (by rw [v.left];exact .inr (by decide)) (Layout.other C v (by decide) (by decide) left)
  obtain ⟨m,hm,_,hb,h₂,_⟩ := C.launch_chart h D v.hl
    (a:=p+1) (.inl rfl) (Layout.other C v right.1 right.2 (Cubic.cyclic_step C.three p).1.symm)
  constructor
  · exact ⟨k,hk,hc _ hk,by rw [C.fixed_target ha (hc _ hk _ v.hi),h₁];rfl⟩
  exact ⟨m,hm,hc _ hm,by rw [C.fixed_target hb (hc _ hm _ v.hl),h₂];exact he⟩

theorem closed_chart (h : C.Ready P) (ht : P.L.card = 3) (hc : C.Joined P) :
    ∃ i j l D, C.Dock P i j l D := by
  obtain ⟨D,hD⟩ := C.prefix_shape h hc
  have get (u : Fin 40) (hu : u.val < 3) : ∃ i ∈ P.L, D (C.src P i) = u := by
    have hv : u.val ∈ range P.L.card := mem_range.mpr (hu.trans_eq ht.symm)
    rw [← hD] at hv
    obtain ⟨i,hi,e⟩ := mem_image.mp hv
    exact ⟨i,hi,Fin.ext e⟩
  obtain ⟨i,hi,h₀⟩ := get 0 (by decide)
  obtain ⟨j,hj,h₁⟩ := get 1 (by decide)
  obtain ⟨l,hl,h₂⟩ := get 2 (by decide)
  have hij : i ≠ j := by rintro rfl;rw [h₀] at h₁;contradiction
  have hil : i ≠ l := by rintro rfl;rw [h₀] at h₂;contradiction
  have hjl : j ≠ l := by rintro rfl;rw [h₁] at h₂;contradiction
  have hv : C.Layout P i j l D :=
    ⟨C.triple_eq ht hi hj hl hij hil hjl,hi,hj,hl,hij,hil,hjl,h₀,h₁,
     by rw [h₂];decide,by rw [h₂];decide,(D.side _ _).mp (by rw [h₀,h₁];exact .inl rfl)⟩
  have eq : (D (C.src P l)).val = 2 := by rw [h₂];rfl
  exact ⟨i,j,l,D,hv,.inl eq,fun e => C.reach_outside h (e.resolve_left (not_not.mpr eq)) hv⟩

theorem skip_two (h : C.Ready P) (v : C.Layout P i j l D) (hf : C.FullAt P i) :
    (D (C.src P l)).val ≠ 3 := by
  intro he
  have hp : D (C.src P l) = 3 := Fin.ext he
  have ho := Layout.other C v (a:=2) (by decide) (by decide) (by rw [hp];decide)
  obtain ⟨k,hk,_,ha,h₁,_⟩ := C.launch_chart h D v.hj (a:=2) (by rw [v.next];exact .inl rfl) ho
  obtain ⟨m,hm,_,hb,h₂,_⟩ := C.launch_chart h D v.hl (a:=2) (by rw [hp];exact .inr rfl) ho
  have hu := hf j v.hj v.ij k hk
  have hw := hf l v.hl v.il m hm
  have eq : C.dst P j k = C.dst P l m :=
    (C.fixed_target ha hu).trans ((D.inj (h₁.trans h₂.symm)).trans (C.fixed_target hb hw).symm)
  exact v.jl (C.out_inj v.hj v.hl hk hm (C.tag_inj hu hw eq)).1

theorem reaches_right (h : C.Ready P) (v : C.Layout P i j l D)
    (hf : C.FullAt P i) (ha : ∀ r ∈ P.L, ¬nextTo (C.src P l) (C.src P r)) :
    C.Reaches P l D ((D (C.src P l)).val+1) := by
  let p := D (C.src P l)
  have ho (x : Fin 40) (hx : nextTo p x) : ∀ u ∈ P.L, D (C.src P u) ≠ x := by
    intro u hu e
    exact ha u hu ((D.side _ _).mp (e.symm ▸ hx))
  obtain ⟨k,hk,b,hb,hb',_⟩ := C.launch_chart h D v.hl (a:=p-1)
    (.inr (sub_add_cancel _ _).symm) (ho _ (.inr (sub_add_cancel _ _).symm))
  obtain ⟨m,hm,a,hg,hg',h₀⟩ := C.launch_chart h D v.hl (a:=p+1)
    (.inl rfl) (ho _ (.inl rfl))
  have he : k ≠ m := by
    rintro rfl
    have e : p-1 = p+1 := hb'.symm.trans ((congrArg D (C.emit_unique h v.hl hk hb hg h₀)).trans hg')
    exact (Cubic.cyclic_step C.three p).2 (by rw [← e,sub_add_cancel])
  have hd : ¬C.Complete P k := by
    intro hc
    obtain ⟨w,hw⟩ := C.axis h hk
    have ht := C.contact_mass h (I:=P.L) ⟨i,v.hi,j,v.hj,v.step⟩ (Subset.refl _) hk hc hw
    have hgain := C.gap_gain h v.hl v.hj hk hw ht hb (hc j v.hj)
    rw [← D.gap_pos,← D.gap_pos (C.src P j) b,v.next,hb'] at hgain
    exact (left_smaller p v.lower v.upper).not_gt hgain
  have hw := C.complete_other h v.hi hf hk hd hm he
  exact ⟨m,hm,hw,by rw [C.fixed_target hg (hw l v.hl),hg'];exact lower_bound p (v.upper.trans_lt
    (by decide : 19 < 39))⟩

theorem open_chart (h : C.Ready P) (ht : P.L.card = 3) (hi : i ∈ P.L) (hf : C.FullAt P i)
    (hn : ¬C.Joined P) : ∃ j l D, C.Dock P i j l D := by
  obtain ⟨j,hj,l,hl,hij,hil,hjl,he,ha⟩ := C.lone h hi hf ht hn
  obtain ⟨D,h₀,h₁⟩ := Chart.choose he
  have hL := C.triple_eq ht hi hj hl hij hil hjl
  let p := D (C.src P l)
  have hn₀ : ¬nextTo p 0 := by rw [← h₀];exact fun e => ha i hi ((D.side _ _).mp e)
  have hn₁ : ¬nextTo p 1 := by rw [← h₁];exact fun e => ha j hj ((D.side _ _).mp e)
  have hne₀ : p ≠ 0 := fun e => hil (C.src_inj h hi hl (D.inj (h₀.trans e.symm)))
  have hne₁ : p ≠ 1 := fun e => hjl (C.src_inj h hj hl (D.inj (h₁.trans e.symm)))
  have harc := away p hn₀ hn₁ hne₀ hne₁
  have out' (r : Label) (hr : r ∈ P.L) : D (C.src P r) ≠ 39 := by
    rw [hL,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · rw [h₀];decide
    · rw [h₁];decide
    exact fun e => harc.2.ne (congrArg Fin.val e)
  obtain ⟨k,hk,a,hz,he',_⟩ := C.launch_chart h D hi (a:=39)
    (by rw [h₀];exact .inr (by decide)) out'
  have hc := C.complete_from_first h hi hj hl hij hil hjl hf hn he hk hz
  obtain ⟨w,hw⟩ := C.axis h hk
  have hm := C.contact_mass h (I:=P.L) ⟨i,hi,j,hj,he⟩ (Subset.refl _) hk hc hw
  have hgain := C.gap_gain h hi hl hk hw hm hz (hc _ hl)
  rw [← D.gap_pos,← D.gap_pos (C.src P l) a,h₀,he'] at hgain
  have hp := to_right p hgain
  have hv : C.Layout P i j l D := ⟨hL,hi,hj,hl,hij,hil,hjl,h₀,h₁,le_trans (by decide) harc.1,hp,he⟩
  have hskip : p.val ≠ 3 := C.skip_two h hv hf
  have hlost : ∃ k ∈ P.T, C.out P i k ∉ C.marked := by
    by_contra! hh
    apply hn
    refine C.clean_joined h ?_ ht
    intro k hk r hr
    by_cases e : i = r
    · exact e ▸ hh k hk
    exact hf r hr e k hk
  exact ⟨j,l,D,hv,.inr ⟨by change 4 ≤ p.val;omega,hlost⟩,
    fun _ => ⟨⟨k,hk,hc,by rw [C.fixed_target hz (hc _ hi),he'];rfl⟩,
      C.reaches_right h hv hf ha⟩⟩

end Scene

end RankCompetition.NR01.Odd.Ten
