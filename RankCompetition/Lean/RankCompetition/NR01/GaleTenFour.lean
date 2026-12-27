module

public import RankCompetition.NR01.GaleTenConsecutive

/-!
# An entire tetrahedral packet at order forty is impossible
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

theorem parallel_of_side (h : C.Ready P)
    (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hu : C.out P i k ∈ C.marked) (hv : C.out P j k ∈ C.marked)
    (hf : nextTo (C.src P i) (C.src P j)) (hg : nextTo (C.dst P i k) (C.dst P j k))
    {w : Ambient} (hw : C.Axis P k w) : C.p.mass w = 0 := by
  have ha := C.launch h hi hk hu
  have hb := C.launch h hj hk hv
  obtain ⟨_,_,_,hne,_⟩ := C.side_ends hg
  have hm := C.expansion h hi hj hk hw ha hb hne hf
  obtain ⟨r,s,hr,hs,_,_,_,he⟩ := C.ratio h hi hj hk hw ha hb
  rw [step_eq C.three hf,step_eq C.three hg] at he
  have hp : (1-r*C.p.mass w)*(1-s*C.p.mass w) = 1 :=
    mul_right_cancel₀ (sub_pos.mpr (step_lt C.three)).ne' (by rw [one_mul];exact he.symm)
  refine hm.eq_or_lt.resolve_right fun he => ?_
  have ht : 1 < 1-r*C.p.mass w := by linarith only [mul_neg_of_pos_of_neg hr he]
  have hu : 1 < 1-s*C.p.mass w := by linarith only [mul_neg_of_pos_of_neg hs he]
  exact (one_lt_mul_of_lt_of_le ht hu.le).ne hp.symm

theorem outside_chart (h : C.Ready P) (D : Chart)
    (hs : P.L.image (fun i => (D (C.src P i)).val) = range P.L.card)
    (hi : i ∈ P.L) (hk : k ∈ P.T) (hv : C.out P i k ∈ C.marked) :
    P.L.card ≤ (D (C.dst P i k)).val := by
  by_contra! hn
  have hm := mem_range.mpr hn
  rw [← hs] at hm
  obtain ⟨j,hj,he⟩ := mem_image.mp hm
  exact C.outside h hi hk hv (mem_image.mpr ⟨j,hj,D.inj (Fin.ext he)⟩)

theorem fall (h : C.Ready P) (D : Chart)
    (hs : P.L.image (fun i => (D (C.src P i)).val) = range P.L.card)
    (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T) (hc : C.Complete P k)
    (he : (D (C.src P i)).val < (D (C.src P j)).val) :
    (D (C.dst P j k)).val < (D (C.dst P i k)).val := by
  have hne : i ≠ j := by rintro rfl;exact lt_irrefl _ he
  have he' : (D (C.src P j)).val < P.L.card :=
    mem_range.mp (hs ▸ mem_image_of_mem (fun i => (D (C.src P i)).val) hj)
  exact ((C.dst_chain h hi hj hk hne (hc _ hi) (hc _ hj)).map D).down he
    (he'.trans_le (C.outside_chart h D hs hi hk (hc _ hi)))
    (he'.trans_le (C.outside_chart h D hs hj hk (hc _ hj)))

theorem testDst (h : C.Ready P) (D : Chart)
    (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L) (hk : k ∈ P.T) (hc : C.Complete P k) :
    Forty.test (D (C.src P i)).val (D (C.dst P i k)).val (D (C.src P j)).val
      (D (C.dst P j k)).val (D (C.src P l)).val (D (C.dst P l k)).val := by
  have he := D.det (C.dst_det h hi hj hl hk (hc _ hi) (hc _ hj) (hc _ hl))
  simp only [root_power] at he
  exact Forty.valid _ _ _ _ _ _ he

theorem side_by_number (D : Chart) (h : (D a).val + 1 = (D b).val) :
    nextTo a b := by
  apply (D.side a b).mp
  left
  apply Fin.ext
  rw [Fin.val_add,show (1:Fin 40).val = 1 by rfl,h,Nat.mod_eq_of_lt (D b).isLt]

theorem rigid_tetra (h : C.Ready P) (ht : P.L.card = 4) (hj : C.Joined P)
    (hk : k ∈ P.T) (hc : C.Complete P k) {w : Ambient} (hw : C.Axis P k w) :
    C.p.mass w = 0 := by
  obtain ⟨D,hs⟩ := C.prefix_shape h hj
  have hget (a : ℕ) (ha : a < 4) : ∃ i ∈ P.L, (D (C.src P i)).val = a := by
    have he : a ∈ range P.L.card := mem_range.mpr (ha.trans_eq ht.symm)
    rw [← hs] at he
    exact mem_image.mp he
  obtain ⟨i,hi,hi'⟩ := hget 0 (by decide)
  obtain ⟨j,hj,hj'⟩ := hget 1 (by decide)
  obtain ⟨l,hl,hl'⟩ := hget 2 (by decide)
  obtain ⟨m,hm,hm'⟩ := hget 3 (by decide)
  have ht' := C.outside_chart h D hs hm hk (hc _ hm)
  rw [ht] at ht'
  have h₁ := C.fall h D hs hi hj hk hc (by omega)
  have h₂ := C.fall h D hs hj hl hk hc (by omega)
  have h₃ := C.fall h D hs hl hm hk hc (by omega)
  have he := C.testDst h D hi hj hl hk hc
  have hf := C.testDst h D hi hj hm hk hc
  rw [hi',hj',hl'] at he
  rw [hi',hj',hm'] at hf
  have hh := four_reverse (D (C.dst P i k)).isLt h₁ h₂ h₃ ht' he hf
  have he₁ : nextTo (C.src P i) (C.src P j) := side_by_number D (by omega)
  exact C.parallel_of_side h hj hi hk (hc _ hj) (hc _ hi) (Or.symm he₁)
    (side_by_number D (by omega)) hw

theorem fortieth_tetra (h : C.Ready P) (hi : i ∈ P.L) (hf : C.FullAt P i)
    (ht : P.L.card = 4) (hu : C.Large) : False := by
  have hex : ∃ k ∈ P.T, C.Complete P k := by
    by_contra! he
    have hs := C.fail_count h hi hf
    have hall : P.T.filter (fun k => ¬C.Within P P.L k) = P.T :=
      filter_eq_self.mpr (fun k hk => he k hk)
    rw [hall,C.transverse_size ht] at hs
    contradiction
  obtain ⟨k,hk,hc⟩ := hex
  obtain ⟨w,hw⟩ := C.axis h hk
  have hj := C.joined_four h hi hf ht
  exact C.small_facet h ht hj hi hk hw (C.rigid_tetra h ht hj hk hc hw)
    (C.launch h hi hk (hc i hi)) hu

end Scene

end RankCompetition.NR01.Odd.Ten
