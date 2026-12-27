module

public import RankCompetition.NR01.GaleTenAxis
public import RankCompetition.NR01.TransferTenCounts

/-!
# Transverse chords and the side through a partially represented star
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

theorem outside (h : C.Ready P) (hi : i ∈ P.L) (hk : k ∈ P.T)
    (hv : C.out P i k ∈ C.marked) : C.dst P i k ∉ C.indices P := by
  intro he
  obtain ⟨j,hj,he⟩ := mem_image.mp he
  exact C.out_ne hi hj hk (C.tag_inj hv (h _ hj).1 he.symm)

theorem dst_ne (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T) (hij : i ≠ j)
    (hu : C.out P i k ∈ C.marked) (hv : C.out P j k ∈ C.marked) :
    C.dst P i k ≠ C.dst P j k :=
  fun e => hij (C.out_inj hi hj hk hk (C.tag_inj hu hv e)).1

theorem src_ne (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hij : i ≠ j) :
    C.src P i ≠ C.src P j :=
  fun e => hij (C.src_inj h hi hj e)

theorem projected (h : C.Ready P) (hi : i ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (hu : C.Emits P i k a) :
    ∃ t : ℝ, 0 < t ∧ 0 ≤ 1 - t * C.p.mass w ∧
      root a = (1 - t * C.p.mass w) • root (C.src P i) + t • C.p.project w := by
  obtain ⟨z,hz⟩ := hu
  have he := C.axis_expand h hi hk hw hz
  have hm := congrArg C.p.mass he
  rw [map_add,map_smul,map_smul,hz.mass,C.old_mass,smul_eq_mul,smul_eq_mul,mul_one] at hm
  have ht : 1 - z k * C.p.mass w = z i / C.old (P.v i) i := by linarith only [hm]
  refine ⟨z k,hz.pos,by rw [ht];exact div_nonneg (hz.nn _) (C.corner_pos h hi).le,?_⟩
  have hp := congrArg C.p.project he
  rw [map_add,map_smul,map_smul,hz.atRoot,C.eq_root (h i hi).1,← ht] at hp
  exact hp

theorem displace (h : C.Ready P) (hi : i ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (hu : C.Emits P i k a) (hm : C.p.mass w = 0) :
    ∃ t : ℝ, 0 < t ∧ root a - root (C.src P i) = t • C.p.project w := by
  obtain ⟨t,ht,_,he⟩ := C.projected h hi hk hw hu
  rw [hm,mul_zero,sub_zero,one_smul,add_comm] at he
  exact ⟨t,ht,sub_eq_iff_eq_add.mpr he⟩

theorem parallel (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (hm : C.p.mass w = 0)
    (ha : C.Emits P i k a) (hb : C.Emits P j k b) :
    ∃ t : ℝ, 0 < t ∧ root b - root (C.src P j) =
      t • (root a - root (C.src P i)) := by
  obtain ⟨r,hr,he⟩ := C.displace h hi hk hw ha hm
  obtain ⟨s,hs,hf⟩ := C.displace h hj hk hw hb hm
  exact ⟨s/r,div_pos hs hr,by rw [he,hf,smul_smul,div_mul_cancel₀ _ hr.ne']⟩

theorem reversed (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (hm : C.p.mass w = 0)
    (ha : C.Emits P i k a) (hb : C.Emits P j k b)
    (hne : C.src P j ≠ b) :
    C.src P i + a = C.src P j + b := by
  obtain ⟨_,_,he⟩ := C.parallel h hi hj hk hw hm ha hb
  apply root_inj n
  rw [Cubic.add_root,Cubic.add_root]
  exact (parallel_product (NeZero.pos n) (is_root _) (is_root _) (is_root _)
    (is_root _) ((root_inj n).ne hne) he).symm

theorem decreases (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (hm : C.p.mass w = 0)
    (ha : C.Emits P i k a) (hb : C.out P j k ∈ C.marked) :
    score (root (C.src P j)) (root a) < score (root (C.src P j)) (root (C.src P i)) := by
  have hn : C.src P j ≠ C.dst P j k := fun e => C.outside h hj hk hb (e ▸ C.inside hj)
  obtain ⟨t,ht,he⟩ := C.parallel h hi hj hk hw hm ha (C.launch h hj hk hb)
  exact Gon.inward (NeZero.pos n) (is_root _) (is_root _) ((root_inj n).ne hn) ht he

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

def bridge (P : C.Cell) (i : Label) (a : Fin n) (hi : i ∈ P.L)
    (ha : a ∉ C.indices P) : Chord n where
  u := root (C.src P i)
  v := root a
  hu := is_root _
  hv := is_root _
  ne := (root_inj n).ne fun e => ha (e ▸ C.inside hi)

theorem bridge_ne (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j)
    (ha : a ∉ C.indices P) (hb : b ∉ C.indices P) :
    (C.bridge P i a hi ha).carrier ≠ (C.bridge P j b hj hb).carrier := by
  intro he
  have hm : root (C.src P i) ∈ (C.bridge P j b hj hb).carrier := by
    rw [← he]
    exact left_mem_affineSpan_pair _ _ _
  rcases Chord.endpoint_of_root (NeZero.pos n) (is_root _) hm with e|e
  · exact C.src_ne h hi hj hne (root_inj n e)
  have he' : C.src P i = b := root_inj n e
  exact hb (he' ▸ C.inside hi)

theorem bridge_separate (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j)
    (ha : a ∉ C.indices P) (hb : b ∉ C.indices P) (hab : a ≠ b) :
    ∀ r, (C.bridge P i a hi ha).IsEndpoint r → ¬(C.bridge P j b hj hb).IsEndpoint r := by
  intro r hr hs
  change r = root (C.src P i) ∨ r = root a at hr
  change r = root (C.src P j) ∨ r = root b at hs
  rcases hr with rfl|rfl <;> rcases hs with e|e
  · exact C.src_ne h hi hj hne (root_inj n e)
  · exact hb ((root_inj n e) ▸ C.inside hi)
  · exact ha ((root_inj n e).symm ▸ C.inside hj)
  exact hab (root_inj n e)

theorem axis_point (h : C.Ready P) (hi : i ∈ P.L) (hk : k ∈ P.T) (hw : C.Axis P k w)
    (hm : C.p.mass w ≠ 0) (ha : a ∉ C.indices P) (he : C.Emits P i k a) :
    (C.p.mass w)⁻¹ • C.p.project w ∈ (C.bridge P i a hi ha).carrier := by
  obtain ⟨t,ht,_,eq⟩ := C.projected h hi hk hw he
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨(t*C.p.mass w)⁻¹,?_⟩
  rw [AffineMap.lineMap_apply_module]
  change (1 - (t*C.p.mass w)⁻¹) • root (C.src P i) + (t*C.p.mass w)⁻¹ • root a = _
  rw [eq,smul_add,smul_smul,smul_smul,← add_assoc,← add_smul,
    show 1 - (t*C.p.mass w)⁻¹ + (t*C.p.mass w)⁻¹ * (1 - t*C.p.mass w) = 0 by
      field_simp;ring,zero_smul,zero_add,
    show (t*C.p.mass w)⁻¹*t=(C.p.mass w)⁻¹ by field_simp]

theorem odd_axis (hn : Odd n) (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L)
    (hl : l ∈ P.L) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hk : k ∈ P.T) (hw : C.Axis P k w) (ha : a ∉ C.indices P)
    (he : C.Emits P i k a) (hv : C.out P j k ∈ C.marked)
    (hu : C.out P l k ∈ C.marked) : C.p.mass w = 0 := by
  by_contra hm
  have hv' := C.outside h hj hk hv
  have hu' := C.outside h hl hk hu
  have hc := Chord.concurrent hn (C.axis_point h hi hk hw hm ha he)
    (C.axis_point h hj hk hw hm hv' (C.launch h hj hk hv))
    (C.axis_point h hl hk hw hm hu' (C.launch h hl hk hu))
    (C.bridge_ne h hi hj hij ha hv') (C.bridge_ne h hi hl hil ha hu')
    (C.bridge_ne h hj hl hjl hv' hu')
  exact C.bridge_separate h hj hl hjl hv' hu' (C.dst_ne hj hl hk hjl hv hu) _ hc.2.1 hc.2.2

theorem other_two (hi : i ∈ P.L) : ∃ j ∈ P.L, ∃ l ∈ P.L, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
  have h1 : 2 ≤ (P.L.erase i).card := by have := card_erase_add_one hi;have := P.three;omega
  obtain ⟨t,_,ht,ht'⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp : (∅ : Face).card ≤ 2) h1
  obtain ⟨j,l,hjl,rfl⟩ := card_eq_two.mp ht'
  have hj := mem_erase.mp (ht (mem_insert_self j _))
  have hl := mem_erase.mp (ht (mem_insert_of_mem (mem_singleton_self l)))
  exact ⟨j,hj.2,l,hl.2,hj.1.symm,hl.1.symm,hjl⟩

theorem zero_complete (hn : Odd n) (h : C.Ready P) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (hc : C.Complete P k) : C.p.mass w = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp ((by decide : 0 < 3).trans_le P.three)
  obtain ⟨j,hj,l,hl,hij,hil,hjl⟩ := C.other_two hi
  exact C.odd_axis hn h hi hj hl hij hil hjl hk hw (C.outside h hi hk (hc i hi))
    (C.launch h hi hk (hc i hi)) (hc j hj) (hc l hl)

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

open scoped ComplexConjugate

theorem score_rev (r s : ℂ) : score r s = score s r := by
  simp [score,Complex.mul_re,mul_comm]

theorem opposite_steps (a b : Fin n) :
    score (root a) (root (b+1)) = score (root b) (root (a-1)) := by
  rw [score_rev,Cubic.step]
  have he : root a = spin n * root (a-1) := by rw [← Cubic.step,sub_add_cancel]
  rw [he]
  have ht : spin n ^ n = 1 := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one
  unfold score
  rw [map_mul,show spin n * root b * (conj (spin n)*conj (root (a-1))) =
      (spin n * conj (spin n)) * (root b * conj (root (a-1))) by ring,
    unit_conj (NeZero.pos n) ht,one_mul]

def FullAt (P : C.Cell) (i : Label) :=
  ∀ j ∈ P.L, i ≠ j → ∀ k ∈ P.T, C.out P j k ∈ C.marked

theorem exit_inward (hn : Odd n) (h : C.Ready P) (hi : i ∈ P.L) (hfull : C.FullAt P i)
    (ha : nextTo (C.src P i) a) (he : a ∉ C.indices P)
    (hj : j ∈ P.L) (hne : i ≠ j) :
    score (root (C.src P j)) (root a) < score (root (C.src P j)) (root (C.src P i)) := by
  obtain ⟨k,hk,hu⟩ := C.leaves h hi ha he
  obtain ⟨w,hw⟩ := C.axis h hk
  obtain ⟨u,hu',l,hl,hiu,hil,hul⟩ := C.other_two hi
  have hm := C.odd_axis hn h hi hu' hl hiu hil hul hk hw he hu
    (hfull u hu' hiu k hk) (hfull l hl hil k hk)
  exact C.decreases h hi hj hk hw hm hu (hfull j hj hne k hk)

theorem side_partner (hn : Odd n) (h : C.Ready P) (hi : i ∈ P.L) (hfull : C.FullAt P i) :
    ∃ j ∈ P.L, i ≠ j ∧ nextTo (C.src P i) (C.src P j) := by
  by_contra! he
  have hv (a : Fin n) (ha : nextTo (C.src P i) a) : a ∉ C.indices P := by
    intro hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    obtain ⟨_,_,_,hne,_⟩ := C.side_ends ha
    exact he j hj (fun e => hne (congrArg (C.src P) e)) ha
  obtain ⟨j,hj,_,_,hij,_⟩ := C.other_two hi
  have ha : nextTo (C.src P i) (C.src P i+1) := .inl rfl
  have hb : nextTo (C.src P i) (C.src P i-1) := .inr (sub_add_cancel _ _).symm
  have h₁ := C.exit_inward hn h hi hfull ha (hv _ ha) hj hij
  have h₂ := C.exit_inward hn h hi hfull hb (hv _ hb) hj hij
  rcases choose_nearer hn.pos (is_root (C.src P i)) (is_root (C.src P j))
    ((root_inj _).ne (C.src_ne h hi hj hij)) with H|H
  · rw [← Cubic.step] at H
    exact h₁.not_ge H
  rw [← Cubic.step,opposite_steps,score_rev (root (C.src P i)) (root (C.src P j))] at H
  exact h₂.not_ge H

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

theorem common_three (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j) (hk : k ∈ P.T) :
    ∃ S : Face, S.card = 3 ∧ S ⊆ active (P.v i).val ∧ S ⊆ active (P.v j).val ∧
      S ⊆ active (C.out P i k).val ∧ S ⊆ active (C.out P j k).val := by
  let S := ((active (P.v i).val).erase j).erase k
  have hj' := mem_active.mpr (P.v_zero hi (P.subset hj) hne.symm)
  have hk' := mem_erase.mpr ⟨fun e : k = j => (packet_T.mp hk).2 (e.symm ▸ hj),C.initial hi hk⟩
  have hu : S ⊆ active (P.v i).val := (erase_subset _ _).trans (erase_subset _ _)
  have hv : S ⊆ active (P.v j).val := by
    intro r hr
    rw [P.act _ hj]
    exact packet_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hr).2).1,
      (packet_erase.mp (by rw [← P.act _ hi];exact hu hr)).2⟩
  refine ⟨S,?_,hu,hv,fun r hr => C.keep (C.initial hi hk) (hu hr) (mem_erase.mp hr).1,
    fun r hr => C.keep (C.initial hj hk) (hv hr) (mem_erase.mp hr).1⟩
  unfold S
  have := card_erase_add_one hj'
  have := card_erase_add_one hk'
  have := C.five (P.v i)
  omega

theorem reverse_step (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (hm : C.p.mass w = 0) (hc : C.Complete P k)
    (he : C.src P j = C.src P i + 1) : C.dst P i k = C.dst P j k + 1 := by
  have hne : C.src P j ≠ C.dst P j k := fun e => C.outside h hj hk (hc _ hj) (e ▸ C.inside hj)
  have eq := C.reversed h hi hj hk hw hm (C.launch h hi hk (hc i hi))
    (C.launch h hj hk (hc j hj)) hne
  rw [he,add_assoc,add_comm (1:Fin n)] at eq
  exact add_left_cancel eq

theorem reflect_side (hn : Odd n) (h : C.Ready P)
    (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j) (hk : k ∈ P.T)
    (hc : C.Complete P k) (hu : C.Stable (C.out P i k)) (hv : C.Stable (C.out P j k))
    (hd : nextTo (C.src P i) (C.src P j)) : Linked (C.out P i k) (C.out P j k) := by
  obtain ⟨w,hw⟩ := C.axis h hk
  have hm := C.zero_complete hn h hk hw hc
  have he : nextTo (C.dst P i k) (C.dst P j k) :=
    hd.elim (fun e => .inr (C.reverse_step h hi hj hk hw hm hc e))
      (fun e => .inl (C.reverse_step h hj hi hk hw hm hc e))
  obtain ⟨S,hs,hs₁,_,hs₂,hs₃⟩ := C.common_three hi hj hne hk
  exact C.side_edge (hc _ hi) (hc _ hj) (h _ hi).1 hu hv (C.out_ne hi hi hk).symm
    (C.out_ne hj hi hk).symm hs hs₂ hs₃ hs₁ he

theorem fresh (hi : i ∈ P.L) (hk : k ∈ P.T) : C.add (P.v i) k ∉ P.U := by
  intro he
  have hs : C.add (P.v i) k ∉ active (P.v i).val := (C.star _).enters _ (C.initial hi hk)
  rw [P.act _ hi] at hs
  have eq : C.add (P.v i) k = i := by
    by_contra hne
    exact hs (packet_erase.mpr ⟨hne,he⟩)
  have ha : C.add (P.v i) k ∈ active (C.out P i k).val :=
    (C.star _).adds _ (C.initial hi hk)
  rw [eq] at ha
  exact C.out_pos hi hk ha

theorem entry (hi : i ∈ P.L) (hk : k ∈ P.T) (l : Label) :
    l ∈ active (C.out P i k).val ↔ l = C.add (P.v i) k ∨ (l ∈ P.U ∧ l ≠ i ∧ l ≠ k) := by
  rw [out,C.exchange (C.initial hi hk),P.act _ hi,mem_erase,mem_insert,packet_erase]
  by_cases e : l = C.add (P.v i) k
  · exact iff_of_true ⟨fun f => C.fresh hi hk (e ▸ (f.symm ▸ (packet_T.mp hk).1 :
      l ∈ P.U)),.inl e⟩ (.inl e)
  tauto

theorem link_entry (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j) (hk : k ∈ P.T) :
    Linked (C.out P i k) (C.out P j k) ↔ C.add (P.v i) k = C.add (P.v j) k := by
  have hj' : j ∈ active (C.out P i k).val := (C.entry hi hk j).mpr (.inr
    ⟨P.subset hj,hne.symm,fun e => (packet_T.mp hk).2 (e ▸ hj)⟩)
  constructor
  · rintro ⟨r,_,_,hkeep⟩
    have hr : j = r := by
      by_contra he
      exact C.out_pos hj hk (hkeep _ hj' he)
    have ha : C.add (P.v i) k ∈ active (C.out P i k).val :=
      (C.entry hi hk _).mpr (.inl rfl)
    have hh := hkeep _ ha fun e => C.fresh hi hk ((e.trans hr.symm).symm ▸ P.subset hj)
    exact ((C.entry hj hk _).mp hh).resolve_right (fun h => C.fresh hi hk h.1)
  intro he
  refine ⟨j,hj',C.out_pos hj hk,?_⟩
  intro r hr hne'
  rw [C.entry hi hk,he] at hr
  rw [C.entry hj hk]
  exact hr.imp_right fun h => ⟨h.1,hne',h.2.2⟩

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

def Clean (P : C.Cell) := ∀ k ∈ P.T, C.Complete P k

def Good (P : C.Cell) (k : Label) := ∀ i ∈ P.L, C.Stable (C.out P i k)

theorem live : C.Live := by
  intro i
  have hh := (counts C.generic C.no_ray C.dim (C.large.trans C.enough)).1
  obtain ⟨z,hz⟩ := faces_full (W:=C.p.dir) (b:=C.c)
    (k:=1) (by rw [Fintype.card_fin,hh];decide) (card_singleton i)
  exact ⟨z,hz (mem_singleton_self i)⟩

theorem pairs_of_full (h : Fintype.card C.Pt = 42) : C.Pairs := by
  have hc := (counts C.generic C.no_ray C.dim (C.large.trans C.enough)).2
  have hp : num C.p.dir C.c 2 = 45 := by
    rcases hc with he|he
    · exact (by decide : ¬ (40:ℕ) = 42) (he.1.symm.trans h) |>.elim
    exact he.2
  intro i j
  obtain ⟨z,hz⟩ := faces_cover (W:=C.p.dir) (b:=C.c)
    (k:=2) (by decide) (by rw [Fintype.card_fin,hp];decide)
    (S:={i,j}) ((card_insert_le _ _).trans (by rw [card_singleton]))
  exact ⟨z,hz (by simp),hz (by simp)⟩

theorem only_one (hx : x ∈ C.marked) (hy : y ∈ C.marked)
    (h : ¬C.Stable x) (g : ¬C.Stable y) : x = y := by
  by_cases he : Fintype.card C.Pt = 42
  · exact C.unique_unstable (C.pairs_of_full he) hx hy h g
  have small : (C.markedᶜ).card ≤ 1 := by
    rw [card_compl,C.mark_card]
    have hc := (counts C.generic C.no_ray C.dim (C.large.trans C.enough)).2
    have h40 : Fintype.card C.Pt = 40 := (hc.resolve_right (fun h => he h.1)).1
    have := C.large
    omega
  obtain ⟨i,hi,hu⟩ := C.extra h
  obtain ⟨j,hj,hv⟩ := C.extra g
  obtain ⟨a,ha⟩ := C.live i
  obtain ⟨b,hb⟩ := C.live j
  obtain ⟨r,hr,hr',_⟩ := C.escape hi hu ha
  obtain ⟨s,hs,hs',_⟩ := C.escape hj hv hb
  have hz : C.pivot x r ∈ C.markedᶜ :=
    mem_compl.mpr fun hm => (C.edge hr).ne (C.old_inj hx hm hr'.symm)
  have ht : C.pivot y s ∈ C.markedᶜ :=
    mem_compl.mpr fun hm => (C.edge hs).ne (C.old_inj hy hm hs'.symm)
  exact C.old_inj hx hy (hr'.symm.trans
    ((congrArg C.old (card_le_one_iff.mp small hz ht)).trans hs'))

theorem good_count (hc : C.Clean P) (ht : P.L.card = 3) :
    2 ≤ (P.T.filter (C.Good P)).card := by
  have hT : P.T.card = 3 := by
    unfold Packet.T
    have hcard {I : Type} [Fintype I] {W : Submodule ℝ (I → ℝ)} {c : I → ℝ}
        (Q : Packet W c) : (Q.U \ Q.L).card = Q.U.card - Q.L.card :=
      card_sdiff_of_subset Q.subset
    rw [hcard P,P.big,C.dim,ht]
  have small : (P.T.filter (fun k => ¬C.Good P k)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro k l hk hl
    obtain ⟨h₁,hk⟩ := mem_filter.mp hk
    obtain ⟨h₂,hl⟩ := mem_filter.mp hl
    unfold Good at hk hl
    push Not at hk hl
    obtain ⟨i,hi,hu⟩ := hk
    obtain ⟨j,hj,hv⟩ := hl
    exact (C.out_inj hi hj h₁ h₂ (C.only_one (hc k h₁ _ hi) (hc l h₂ _ hj) hu hv)).2
  have he := card_filter_add_card_filter_not (s:=P.T) (C.Good P)
  have ht' := Nat.add_le_add_left small (P.T.filter (C.Good P)).card
  have hh : P.T.card ≤ (P.T.filter (C.Good P)).card + 1 := by
    rw [← he]
    exact ht'
  omega

theorem flat_transfer (hn : Odd n) (h : C.Ready P) (hc : C.Clean P) (ht : P.L.card = 3)
    (hk : k ∈ P.T) (hg : C.Good P k) (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j) :
    Linked (C.out P i k) (C.out P j k) := by
  have step (r : Label) (hr : r ∈ P.L) :
      ∃ t ∈ P.L, r ≠ t ∧ C.add (P.v r) k = C.add (P.v t) k := by
    obtain ⟨t,ht,he,hs⟩ := C.side_partner hn h hr (fun _ hj _ k hk => hc k hk _ hj)
    exact ⟨t,ht,he,(C.link_entry hr ht he hk).mp
      (C.reflect_side hn h hr ht he hk (hc _ hk) (hg _ hr) (hg _ ht) hs)⟩
  obtain ⟨r,hr,hir,he⟩ := step i hi
  obtain ⟨s,hs,hjs,hf⟩ := step j hj
  apply (C.link_entry hi hj hne hk).mpr
  by_cases e : r = j
  · rwa [e] at he
  by_cases f : s = i
  · rw [f] at hf
    exact hf.symm
  have eq : r = s := by
    by_contra g
    have hsub : ({i,j,r,s} : Face) ⊆ P.L := by
      simp only [insert_subset_iff,singleton_subset_iff,hi,hj,hr,hs,and_self]
    have hle := card_le_card hsub
    rw [ht,card_insert_of_notMem (by simp [hne,hir,Ne.symm f]),
      card_insert_of_notMem (by simp [Ne.symm e,hjs]),
      card_insert_of_notMem (by simp [g]),card_singleton] at hle
    omega
  rw [eq] at he
  exact he.trans hf.symm

end Scene

end RankCompetition.NR01.Odd.Ten
