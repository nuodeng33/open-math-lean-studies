module

public import TensorFrontiers.TR10.HighDegree.Room

/-! Bounding slot substitutions outside the class of equal row actions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

namespace System

variable {T : Tensor d n} {F : Frame T r} (S : System F)
  {x : Config d n} {I C : Finset (Fin d)} {h i : Fin d}

def classOf (h : Fin d) : Finset (Fin d) :=
  univ.filter fun i => S.Aligned i h

theorem in_class : i ∈ S.classOf h ↔ S.Aligned i h := by
  simp [classOf]

theorem outside_subset (hs : Symmetric T) (hx : Large F.m x I) (hh : h ∈ Iᶜ) :
    Iᶜ ⊆ S.classOf h := by
  intro i hi
  exact S.in_class.mpr (S.aligned_of_large hs hx (mem_compl.mp hi) (mem_compl.mp hh))

def good (x : Config d n) (I : Finset (Fin d)) (i k : Fin d) : Prop :=
  dirs F.m x (I.erase i) ⊔ S.reach k (F.m x) = dirs F.m x I

theorem few_good (hd : 3 ≤ d) (hs : Symmetric T) (hr : Room F.m) (hx : Minimal F.m x I)
    (hfat : Ceiling F.m (d-1) ∨ Fat F.m x I) (hh : h ∈ Iᶜ)
    (hi : i ∈ I) (hbad : i ∉ S.classOf h) :
    ((Iᶜ).filter (S.good x I i)).card < gap F.m x I i := by
  by_contra! hg
  obtain ⟨K, hK, hk⟩ := Finset.exists_subset_card_eq hg
  have hKI : K ⊆ Iᶜ := Finset.Subset.trans hK (Finset.filter_subset _ _)
  have hdis : Disjoint I K :=
    Finset.disjoint_left.mpr fun j hj hjK => (mem_compl.mp (hKI hjK)) hj
  have he (k : Fin d) (hmem : k ∈ K) :
      dirs F.m x (I.erase i) ⊔ S.reach k (F.m x) = dirs F.m x I :=
    (mem_filter.mp (hK hmem)).2
  have hdim : finrank ℂ (dirs F.m x I) ≤ finrank ℂ (dirs F.m x (I.erase i)) + K.card := by
    rw [hk, gap]
    omega
  obtain ⟨y, hy⟩ := S.replace hx.toLarge (erase_subset _ _) hdis he hdim
  have himp (k : Fin d) (hki : k ∈ Iᶜ) (J : Finset (Fin d))
      (hi' : i ∉ J) (hk' : k ∉ J) (z : Config d n) (hz : Large F.m z J) : False := by
    apply hbad
    apply S.in_class.mpr
    exact S.aligned_trans (S.aligned_of_large hs hz hi' hk')
      (S.aligned_of_large hs hx.toLarge (mem_compl.mp hki) (mem_compl.mp hh))
  have heq : K = Iᶜ := by
    apply Finset.Subset.antisymm hKI
    intro k hki
    by_contra hnk
    apply himp k hki _ _ _ y hy
    · exact fun ha => (mem_union.mp ha).elim (notMem_erase _ _)
        (fun e => Finset.disjoint_left.mp hdis hi e)
    · exact fun ha => (mem_union.mp ha).elim
        (fun e => (mem_compl.mp hki) (mem_erase.mp e).2) hnk
  have hsing : I.erase i = ∅ := by
    by_contra! hn
    have hlt := hr.gap_lt hd (packet_cont F.E) hx hfat hi
      hn
    rw [← hk, heq] at hlt
    exact lt_irrefl _ hlt
  rw [hsing, Finset.empty_union, heq] at hy
  have hmin : Minimal F.m y Iᶜ := by
    refine ⟨hy, ?_⟩
    intro k hki z hz
    exact himp k hki _ (fun e => mem_compl.mp (mem_erase.mp e).2 hi)
      (notMem_erase _ _) z hz
  have h2 := hr.spare hd (packet_cont F.E) hmin
  have hcard := Finset.card_erase_add_one hi
  rw [compl_compl] at h2
  rw [hsing, Finset.card_empty] at hcard
  omega

end System

end TensorFrontiers.TR10.HighDegree
