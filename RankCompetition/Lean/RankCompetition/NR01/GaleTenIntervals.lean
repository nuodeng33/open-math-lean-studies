module

public import RankCompetition.NR01.GaleTenChords
public import RankCompetition.NR01.TransferAlternation
public import RankCompetition.NR01.ShadowMetric

/-!
# Projecting a consecutive simplex packet along a transverse direction
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

open RankCompetition.NR01.Transfer
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n] {a b i j : Fin n}

def areaForm (a b : Fin n) : ℂ →ₗ[ℝ] ℝ where
  toFun z := (root b - root a).re * z.im - (root b - root a).im * z.re
  map_add' := by intro x y; rw [Complex.add_re,Complex.add_im]; ring
  map_smul' := by
    intro r z
    rw [Complex.smul_re,Complex.smul_im,RingHom.id_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    ring

omit [NeZero n] in
theorem area_eq (a b i : Fin n) : areaForm a b (root i - root a) = orient a b i := by
  simp only [areaForm,LinearMap.coe_mk,AddHom.coe_mk,Complex.sub_re,Complex.sub_im,
    root_re,root_im,orient]
  ring

omit [NeZero n] in
theorem area_pos (hn : 3 ≤ n) (h : Around a b i) :
    0 < areaForm a b (root i - root a) := by
  have ht := h.turn_pos hn
  rw [orient_eq] at ht
  rw [area_eq]
  exact pos_of_mul_pos_right ht
    (mul_nonneg (mul_nonneg zero_le_two (cos_pos hn).le) (sin_pos hn).le)

omit [NeZero n] in
theorem area_neg (hn : 3 ≤ n) (h : Around a i b) :
    areaForm a b (root i - root a) < 0 := by
  have ht := area_pos hn h
  rw [area_eq] at ht ⊢
  rw [show orient a b i = -orient a i b by unfold orient;ring]
  exact neg_neg_of_pos ht

theorem area_parallel (h : a+b=i+j) : areaForm a b (root j - root i) = 0 := by
  have key (x y : Fin n) : root (x+y) * conj (root y-root x) = -(root y-root x) := by
    rw [Cubic.add_root,map_sub]
    linear_combination root x * unit_conj (NeZero.pos n) (is_root y)
      - root y * unit_conj (NeZero.pos n) (is_root x)
  have h₁ := key a b
  have h₂ := key i j
  rw [h] at h₁
  have he : conj (root b - root a) * (root j - root i) =
      conj (root j-root i) * (root b-root a) := by
    linear_combination conj (root b-root a) * h₂ - conj (root j-root i) * h₁
  have hi := congrArg Complex.im he
  simp only [areaForm,LinearMap.coe_mk,AddHom.coe_mk,Complex.mul_im,Complex.conj_re,
    Complex.conj_im] at hi ⊢
  linarith only [hi]

theorem no_cut_side (hn : 3 ≤ n) (_ha : i ≠ a) (hb : i ≠ b)
    (ha' : i+1 ≠ a) (hb' : i+1 ≠ b) :
    Around a b i ↔ Around a b (i+1) := by
  have hs : (i+1).val = i.val+1 ∨ (i+1).val = 0 ∧ i.val+1=n := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
    by_cases h : i.val+1 < n
    · exact .inl (Nat.mod_eq_of_lt h)
    rw [show i.val+1=n by omega,Nat.mod_self]
    omega
  unfold Around
  omega

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

def Joined (P : C.Cell) : Prop :=
  ∀ f : Fin n → Prop,
    (∀ a ∈ C.indices P, ∀ b ∈ C.indices P, nextTo a b → (f a ↔ f b)) →
    ∀ a ∈ C.indices P, ∀ b ∈ C.indices P, f a ↔ f b

def End (P : C.Cell) (d : Fin n) (a : Fin n) :=
  a ∈ C.indices P ∧ a+d ∉ C.indices P

theorem reaches_end (h : C.Ready P) (d : Fin n) (hd : d = 1 ∨ d = -1)
    (f : Fin n → Prop)
    (hf : ∀ a ∈ C.indices P, ∀ b ∈ C.indices P, nextTo a b → (f a ↔ f b))
    (ha : a ∈ C.indices P) : ∃ b, C.End P d b ∧ (f a ↔ f b) := by
  by_contra hn
  have ht (r : ℕ) : a + r • d ∈ C.indices P ∧ (f a ↔ f (a + r • d)) := by
    induction r with
    | zero => simp [ha]
    | succ r ih =>
      rw [succ_nsmul,← add_assoc]
      let u := a + r • d
      have hu : u+d ∈ C.indices P := by
        by_contra he
        exact hn ⟨u,⟨ih.1,he⟩,ih.2⟩
      have he : nextTo u (u+d) := by
        rcases hd with e|e
        · exact Or.inl (by rw [e])
        exact Or.inr (by rw [e,add_assoc,neg_add_cancel,add_zero])
      exact ⟨hu,ih.2.trans (hf u ih.1 _ hu he)⟩
  have rep (j : Fin n) : j.val • (1:Fin n) = j := by
    have aux (q : ℕ) (hq : q < n) : (q • (1:Fin n)).val = q := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [succ_nsmul,Fin.val_add,ih (by omega),Fin.val_one',
          Nat.mod_eq_of_lt (by have := C.large;omega : 1 < n),Nat.mod_eq_of_lt hq]
    exact Fin.ext (aux _ j.isLt)
  have all : (univ : Finset (Fin n)) ⊆ C.indices P := by
    intro b _
    rcases hd with rfl|e
    · have he := (ht (b-a).val).1
      rw [rep,show a+(b-a)=b by abel] at he
      exact he
    have he := (ht (a-b).val).1
    rw [e,smul_neg,rep,← sub_eq_add_neg,sub_sub_cancel] at he
    exact he
  have hu := card_le_card all
  rw [card_univ,Fintype.card_fin,C.card_indices h] at hu
  have hv := card_le_card P.subset
  rw [P.big,C.dim] at hv
  have := C.large
  omega

theorem joined_of_unique (h : C.Ready P) (d : Fin n) (hd : d = 1 ∨ d = -1)
    (hu : ∀ a b, C.End P d a → C.End P d b → a = b) : C.Joined P := by
  intro f hf a ha b hb
  obtain ⟨x,hx,he⟩ := C.reaches_end h d hd f hf ha
  obtain ⟨y,hy,hg⟩ := C.reaches_end h d hd f hf hb
  rw [hu _ _ hx hy] at he
  exact he.trans hg.symm

theorem two_steps (a b d : Fin n) (hn : a ≠ b) (hd : d = 1 ∨ d = -1)
    (ha : score (root b) (root (a+d)) < score (root b) (root a))
    (hb : score (root a) (root (b+d)) < score (root a) (root b)) : False := by
  have hh := choose_nearer (NeZero.pos n) (is_root a) (is_root b) ((root_inj n).ne hn)
  rw [← Cubic.step,← Cubic.step] at hh
  rcases hd with rfl|e
  · exact hh.elim ha.not_ge hb.not_ge
  rw [opposite_steps,opposite_steps,score_rev (root b) (root a)] at hh
  rw [e,← sub_eq_add_neg,score_rev (root b) (root a)] at ha
  rw [e,← sub_eq_add_neg] at hb
  exact hh.elim hb.not_ge ha.not_ge

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

def Reliable (P : C.Cell) (i : Label) : Prop :=
  ∀ k ∈ P.T, C.out P i k ∈ C.marked

theorem rich_axis (hn : Odd n) (h : C.Ready P) (hi : i ∈ P.L) (hfull : C.FullAt P i)
    (ht : P.L.card = 4) (hk : k ∈ P.T) (hw : C.Axis P k w) : C.p.mass w = 0 := by
  obtain ⟨j,hj,l,hl,hij,hil,hjl⟩ := C.other_two hi
  have hs : ({i,j,l} : Face).card = 3 := card_eq_three.mpr ⟨_,_,_,hij,hil,hjl,rfl⟩
  obtain ⟨u,hu,hne⟩ := exists_mem_notMem_of_card_lt_card (s:={i,j,l}) (t:=P.L)
    (by rw [ht,hs];decide)
  simp only [mem_insert,mem_singleton,not_or] at hne
  have hm := hfull u hu (Ne.symm hne.1) k hk
  exact C.odd_axis hn h hu hj hl hne.2.1 hne.2.2 hjl hk hw (C.outside h hu hk hm)
    (C.launch h hu hk hm) (hfull _ hj hij _ hk) (hfull _ hl hil _ hk)

theorem tetra_joined (hn : Odd n) (h : C.Ready P) (hi : i ∈ P.L)
    (hfull : C.FullAt P i) (ht : P.L.card = 4) : C.Joined P := by
  obtain ⟨j,hj,_,hs⟩ := C.side_partner hn h hi hfull
  have hex : ∃ d : Fin n, (d = 1 ∨ d = -1) ∧ C.src P i + d ∈ C.indices P := by
    rcases hs with he|he
    · exact ⟨1,.inl rfl,he ▸ C.inside hj⟩
    exact ⟨-1,.inr rfl,by rw [he,add_assoc,add_neg_cancel,add_zero];exact C.inside hj⟩
  obtain ⟨d,hd,he⟩ := hex
  have decrease (a b : Fin n) (ha : C.End P d a) (hb : C.End P d b) :
      score (root b) (root (a+d)) < score (root b) (root a) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha.1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb.1
    have hs : nextTo (C.src P u) (C.src P u+d) := by
      rcases hd with e|e
      · exact .inl (by rw [e])
      exact .inr (by rw [e,add_assoc,neg_add_cancel,add_zero])
    have hiv : i ≠ v := by
      rintro rfl
      exact hb.2 he
    obtain ⟨k,hk,hak⟩ := C.leaves h hu hs ha.2
    obtain ⟨w,hw⟩ := C.axis h hk
    exact C.decreases h hu hv hk hw (C.rich_axis hn h hi hfull ht hk hw)
      hak (hfull v hv hiv k hk)
  apply C.joined_of_unique h d hd
  intro a b ha hb
  by_contra e
  exact two_steps a b d e hd (decrease _ _ ha hb) (decrease _ _ hb ha)

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

def coef (P : C.Cell) (x : C.Pt) (i : Label) : ℝ :=
  C.old x i / C.old (P.v i) i

theorem coef_nn (x : C.Pt) (i : Label) : 0 ≤ C.coef P x i := div_nonneg (C.old_nn _ _) (C.old_nn _ _)

theorem on_slice (h : C.Ready P) (hk : k ∈ P.T) (hw : C.Axis P k w)
    (hx : ∀ j ∈ P.T, j ≠ k → j ∈ active x.val) :
    C.old x = (∑ i ∈ P.L, C.coef P x i • C.old (P.v i)) + C.old x k • w := by
  apply sub_eq_zero.mp
  apply C.determines h
  · exact C.p.space.sub_mem (C.old_mem _)
      (C.p.space.add_mem (C.p.space.sum_mem fun _ _ => C.p.space.smul_mem _ (C.old_mem _))
        (C.p.space.smul_mem _ hw.mem))
  intro j hj
  rw [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hjk : j = k
  · subst j
    have hs : ∀ i ∈ P.L, (C.coef P x i • C.old (P.v i)) k = 0 := by
      intro i hi
      rw [Pi.smul_apply,C.old_zero (C.initial hi hk),smul_zero]
    rw [sum_eq_zero hs,hw.here,mul_one,zero_add,sub_self]
  rw [hw.zeros j hj hjk,mul_zero,add_zero]
  have hs (i : Label) (hi : i ∈ P.L) (he : i ≠ j) :
      (C.coef P x i • C.old (P.v i)) j = 0 := by
    rw [Pi.smul_apply,C.corner_zero hi hj he.symm,smul_zero]
  by_cases hL : j ∈ P.L
  · rw [sum_eq_single_of_mem j hL hs,Pi.smul_apply,smul_eq_mul,coef,
      div_mul_cancel₀ _ (C.corner_pos h hL).ne',sub_self]
  have ht := hx j (packet_T.mpr ⟨hj,hL⟩) hjk
  rw [sum_eq_zero (fun i hi => hs _ hi fun e => hL (e ▸ hi)),C.old_zero ht,sub_zero]

theorem on_line (h : C.Ready P) (hk : k ∈ P.T) (hw : C.Axis P k w)
    (hm : C.p.mass w = 0) (hx : ∀ j ∈ P.T, j ≠ k → j ∈ active x.val)
    (hz : x ∈ C.marked) (f : ℂ →ₗ[ℝ] ℝ) (hf : f (C.p.project w) = 0) :
    (∑ i ∈ P.L, C.coef P x i) = 1 ∧
    (∑ i ∈ P.L, C.coef P x i * f (root (C.src P i) - root (C.tag x))) = 0 := by
  have he := C.on_slice h hk hw hx
  have h₁ := congrArg C.p.mass he
  simp only [map_add,map_sum,map_smul,hm,C.old_mass,smul_eq_mul,mul_one,mul_zero,add_zero] at h₁
  refine ⟨h₁.symm,?_⟩
  have h₂ := congrArg (fun y => f (C.p.project y)) he
  simp only [map_add,map_sum,map_smul,hf,C.eq_root hz,smul_eq_mul,mul_zero,add_zero] at h₂
  simp only [map_sub,mul_sub,sum_sub_distrib,← sum_mul,← h₁,one_mul]
  rw [h₂,sub_eq_zero]
  exact sum_congr rfl (fun i hi => by rw [C.eq_root (h i hi).1];rfl)

theorem neither_sign (h : C.Ready P) (hk : k ∈ P.T) (hw : C.Axis P k w)
    (hm : C.p.mass w = 0) (hx : ∀ j ∈ P.T, j ≠ k → j ∈ active x.val)
    (hz : x ∈ C.marked) (f : ℂ →ₗ[ℝ] ℝ) (hf : f (C.p.project w) = 0)
    (hp : ∀ i ∈ P.L, 0 < f (root (C.src P i) - root (C.tag x))) : False := by
  obtain ⟨h₁,h₂⟩ := C.on_line h hk hw hm hx hz f hf
  have h₀ := sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (C.coef_nn (P:=P) x i) (hp i hi).le) |>.mp h₂
  have h₃ : (∑ i ∈ P.L, C.coef P x i) = 0 :=
    sum_eq_zero fun i hi => (mul_eq_zero.mp (h₀ i hi)).resolve_right (hp i hi).ne'
  exact zero_ne_one (h₃.symm.trans h₁)

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

open RankCompetition.NR01.Transfer
open scoped ComplexConjugate

def tangentForm (a : Fin n) : ℂ →ₗ[ℝ] ℝ where
  toFun z := -score z (root a)
  map_add' := by intro x y; simp [score,add_mul]; ring
  map_smul' := by
    intro r x
    simp only [score,Complex.mul_re,Complex.smul_re,Complex.smul_im,
      RingHom.id_apply,smul_eq_mul]
    ring

omit [NeZero n] in
theorem tangent_pos (hn : 3 ≤ n) (h : a ≠ b) :
    0 < tangentForm a (root b - root a) := by
  have hh := (chord_score hn (is_root b) (is_root a) ((root_inj _).ne h.symm)).trans_lt (step_lt hn)
  rw [map_sub]
  change 0 < -score (root b) (root a) - -score (root a) (root a)
  rw [self_score (by omega : 0 < n) (is_root a)]
  linarith only [hh]

theorem tangent_chord (r : Fin n) (h : r+r=a+b) :
    tangentForm r (root b - root a) = 0 := by
  have e := congrArg root h
  rw [Cubic.add_root,Cubic.add_root] at e
  have hr : root b * conj (root r) = conj (root a * conj (root r)) := by
    rw [map_mul,starRingEnd_self_apply]
    apply mul_left_cancel₀ (nonzero (NeZero.pos n) (is_root a))
    rw [← mul_assoc,← e,mul_assoc,unit_conj (NeZero.pos n) (is_root r),mul_one,
      ← mul_assoc,unit_conj (NeZero.pos n) (is_root a),one_mul]
  rw [map_sub]
  change -score (root b) (root r) - -score (root a) (root r) = 0
  rw [score,score,hr,Complex.conj_re,sub_self]

theorem tag_constraint (h : C.Ready P) (hc : C.Joined P)
    (hi : i ∈ P.L) (hk : k ∈ P.T) (hw : C.Axis P k w)
    (hm : C.p.mass w = 0) (ha : C.Emits P i k a)
    (hx : ∀ j ∈ P.T, j ≠ k → j ∈ active x.val)
    (hz : x ∈ C.marked) :
    C.tag x ∈ C.indices P ∨ C.src P i + a - C.tag x ∈ C.indices P := by
  let r := C.tag x
  let s := C.src P i + a - r
  have he : r+s = C.src P i + a := by unfold s;abel
  by_contra! hn
  have hr : r ∉ C.indices P := hn.1
  have hs : s ∉ C.indices P := hn.2
  have kill (f : ℂ →ₗ[ℝ] ℝ) (hu : f (root a - root (C.src P i)) = 0) :
      f (C.p.project w) = 0 := by
    obtain ⟨t,ht,he⟩ := C.displace h hi hk hw ha hm
    rw [he,map_smul,smul_eq_mul] at hu
    exact (mul_eq_zero.mp hu).resolve_left ht.ne'
  by_cases hrs : r = s
  · rw [← hrs] at he
    exact C.neither_sign h hk hw hm hx hz _ (kill _ (tangent_chord r he))
      (fun _ hj => tangent_pos C.three (fun e => hr (e.symm ▸ C.inside hj)))
  have outside (d : Fin n) (hd : d ∈ C.indices P) : d ≠ r ∧ d ≠ s :=
    ⟨fun e => hr (e ▸ hd),fun e => hs (e ▸ hd)⟩
  have cons (d : Fin n) (hd : d ∈ C.indices P) (e : Fin n) (he : e ∈ C.indices P)
      (hde : nextTo d e) : Around r s d ↔ Around r s e := by
    rcases hde with rfl|rfl
    · exact no_cut_side C.three (outside _ hd).1 (outside _ hd).2 (outside _ he).1 (outside _ he).2
    exact (no_cut_side C.three (outside _ he).1 (outside _ he).2 (outside _ hd).1 (outside _ hd).2).symm
  have all := hc (Around r s) cons _ (C.inside hi)
  have hkf := kill _ (area_parallel he)
  by_cases hpos : Around r s (C.src P i)
  · exact C.neither_sign h hk hw hm hx hz _ hkf fun _ hj =>
      area_pos C.three ((all _ (C.inside hj)).mp hpos)
  apply C.neither_sign h hk hw hm hx hz (-(areaForm r s)) (by rw [LinearMap.neg_apply,hkf,neg_zero])
  intro j hj
  have hne := outside _ (C.inside hj)
  have hl := (around_cases hrs hne.1.symm hne.2.symm).resolve_left
    (fun hu => hpos ((all _ (C.inside hj)).mpr hu))
  exact neg_pos.mpr (area_neg C.three hl)

end Scene

end RankCompetition.NR01.Odd.Ten
