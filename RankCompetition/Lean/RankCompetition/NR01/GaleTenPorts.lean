module

public import RankCompetition.NR01.GaleTenDouble
public import RankCompetition.NR01.GaleTenOrder39

/-!
# Counting which sources can supply polygon sides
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

def Supplies (P : C.Cell) (i k : Label) : Prop :=
  ∃ a, nextTo (C.src P i) a ∧ a ∉ C.indices P ∧ C.Emits P i k a

def ports (P : C.Cell) (I : Face) (k : Label) : Face := I.filter fun i => C.Supplies P i k

def exits (P : C.Cell) (i : Label) : Face := P.T.filter (C.Supplies P i)

def Within (P : C.Cell) (I : Face) (k : Label) : Prop :=
  ∀ i ∈ I, C.out P i k ∈ C.marked

def touching (P : C.Cell) (I : Face) : Prop :=
  ∃ i ∈ I, ∃ j ∈ I, nextTo (C.src P i) (C.src P j)

theorem dst_chain (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hne : i ≠ j) (hu : C.out P i k ∈ C.marked) (hv : C.out P j k ∈ C.marked) :
    Chain (C.src P i) (C.src P j) (C.dst P i k) (C.dst P j k) := by
  have ha := C.outside h hi hk hu
  have hb := C.outside h hj hk hv
  have he := C.dst_ne hi hj hk hne hu hv
  exact ⟨C.axis_order h hi hj hk (C.launch h hi hk hu) (C.launch h hj hk hv) hne ha hb he,
    C.src_ne h hi hj hne,fun e => ha (e ▸ C.inside hi),fun e => hb (e ▸ C.inside hi),
    fun e => ha (e ▸ C.inside hj),fun e => hb (e ▸ C.inside hj),he⟩

theorem dst_det (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L)
    (hk : k ∈ P.T) (hu : C.out P i k ∈ C.marked) (hv : C.out P j k ∈ C.marked)
    (hz : C.out P l k ∈ C.marked) :
    chordDet (root (C.src P i)) (root (C.dst P i k))
      (root (C.src P j)) (root (C.dst P j k)) (root (C.src P l)) (root (C.dst P l k)) = 0 :=
  C.det_three h hi hj hl hk (C.launch h hi hk hu) (C.launch h hj hk hv) (C.launch h hl hk hz)
    (fun e => C.outside h hi hk hu (e ▸ C.inside hi))

theorem side_dst (hs : C.Supplies P i k) (hv : C.out P i k ∈ C.marked) :
    nextTo (C.src P i) (C.dst P i k) := by
  obtain ⟨a,ha,_,he⟩ := hs
  rwa [C.fixed_target he hv]

theorem emit_unique (h : C.Ready P) (hi : i ∈ P.L) (hk : k ∈ P.T)
    (ha : C.Emits P i k a) (hb : C.Emits P i k b)
    (h₀ : b ∉ C.indices P) : a = b := by
  obtain ⟨w,hw⟩ := C.axis h hk
  obtain ⟨r,hr,_,he⟩ := C.projected h hi hk hw ha
  obtain ⟨s,_,_,hf⟩ := C.projected h hi hk hw hb
  have eq : root b - root (C.src P i) = (s/r) • (root a - root (C.src P i)) := by
    rw [he,hf,sub_smul,sub_smul,one_smul]
    rw [show root (C.src P i) - (r*C.p.mass w) • root (C.src P i) +
      r • C.p.project w - root (C.src P i) =
      r • (C.p.project w - C.p.mass w • root (C.src P i)) by
        rw [smul_sub,smul_smul];abel]
    rw [smul_smul,div_mul_cancel₀ _ hr.ne',smul_sub,smul_smul]
    abel
  have he' : C.src P i ≠ b := fun e => h₀ (e ▸ C.inside hi)
  have hp := parallel_product (by decide : 0 < 40) (is_root _) (is_root _) (is_root _)
    (is_root _) ((root_inj _).ne he') eq
  exact root_inj _ (mul_left_cancel₀ (nonzero (by decide : 0 < 40)
    (is_root (C.src P i))) hp.symm)

theorem ports_size (h : C.Ready P) (hs : I ⊆ P.L) (hk : k ∈ P.T) :
    (C.ports P I k).card ≤ 2 := by
  by_contra! he
  obtain ⟨R,_,hr,ht⟩ := exists_subsuperset_card_eq (empty_subset _)
    (by simp : (∅ : Face).card ≤ 3) (show 3 ≤ (C.ports P I k).card from he)
  obtain ⟨i,j,l,hij,hil,hjl,rfl⟩ := card_eq_three.mp ht
  have hi := mem_filter.mp (hr (mem_insert_self _ _))
  have hj := mem_filter.mp (hr (mem_insert_of_mem (mem_insert_self _ _)))
  have hl := mem_filter.mp (hr (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  obtain ⟨a,ha,h₁,he⟩ := hi.2
  obtain ⟨b,hb,h₂,hf⟩ := hj.2
  obtain ⟨c,hc,h₃,hg⟩ := hl.2
  have hu := hs hi.1
  have hv := hs hj.1
  have hw := hs hl.1
  exact only_sides ha hb hc (C.src_ne h hu hv hij) (C.src_ne h hu hw hil) (C.src_ne h hv hw hjl)
    (fun e => h₁ (e ▸ C.inside hv)) (fun e => h₁ (e ▸ C.inside hw))
    (fun e => h₂ (e ▸ C.inside hw)) (fun e => h₂ (e ▸ C.inside hu))
    (fun e => h₃ (e ▸ C.inside hu)) (fun e => h₃ (e ▸ C.inside hv))
    (C.det_three h hu hv hw hk he hf hg (fun e => h₁ (e ▸ C.inside hu)))

end Scene

end RankCompetition.NR01.Odd.Ten
