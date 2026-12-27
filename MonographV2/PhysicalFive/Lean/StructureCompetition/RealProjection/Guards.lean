module

public import StructureCompetition.RealProjection.Specialize

/-! Finite leading-coefficient tests and all lower-degree remainders at a root. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

open scoped Classical

variable {R : Type*} [CommRing R]

def Agrees (S : Finset R) (x y : R →+* ℝ) :=
  ∀ r ∈ S, SameSign (x r) (y r)

def heads (B : Finset R[X]) :=
  B.biUnion fun q => (cuts q).image leadingCoeff

def remAt (p q : R[X]) :=
  if h : 0 < q.natDegree then (pseudo_exists p h).choose else 0

def residues (p : R[X]) (B : Finset R[X]) :=
  B.biUnion fun q => (cuts q).image (remAt p)

def smaller (p : R[X]) (B : Finset R[X]) :=
  insert (shorten p) (B ∪ residues p B)

variable {B : Finset R[X]} {p q v : R[X]} {x y : R →+* ℝ} {a b : ℝ}

lemma cut_degree (h : v ∈ cuts q) : v.natDegree ≤ q.natDegree := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  clear hi h
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    by_cases hd : 0 < (shorten^[i] q).natDegree
    · exact (shorten_lt hd).le.trans ih
    have hq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hd)
    have hz (r : R) : shorten (C r) = 0 := by simp [shorten]
    rw [hq,hz,natDegree_zero]
    exact Nat.zero_le _

lemma Agrees.leads (h : Agrees (heads B) x y) (hq : q ∈ B) : Leads q x y :=
  fun v hv => h _ (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩)

lemma base_smaller (p : R[X]) (B : Finset R[X]) : B ⊆ smaller p B :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

lemma residue_lt (hp : 0 < p.natDegree)
    (hb : ∀ q ∈ B, q.natDegree ≤ p.natDegree) (hv : v ∈ residues p B) :
    v.natDegree < p.natDegree := by
  obtain ⟨q,hq,he⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
  unfold remAt
  split_ifs with h
  · exact (pseudo_exists p h).choose_spec.choose_spec.1.trans_le
      ((cut_degree hu).trans (hb _ hq))
  simpa using hp

theorem pivot_sign (hl : Agrees (heads B) x y) (hm : Match (smaller p B) x a y b)
    (ht : Boundary B x a) : SameSign (value x a p) (value y b p) := by
  obtain ⟨q,hq,hn,hx⟩ := ht
  have hy := (hm q (base_smaller _ _ hq)).zero.mp hx
  have hh := hl.leads hq
  obtain ⟨u,hu,_,hlc,hu1,hu2⟩ := hh.resolve.resolve_left (fun h => hn h.1)
  have h0 : value x a u = 0 := by rw [value,hu1]; exact hx
  have h1 : value y b u = 0 := by rw [value,hu2]; exact hy
  have deg : 0 < u.natDegree := by
    by_contra! h
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have hn' : u.map x = 0 := by
      rw [value,he,Polynomial.map_C,eval_C] at h0
      rw [he,Polynomial.map_C,h0,map_zero]
    exact hn (hu1.symm.trans hn')
  have hr : remAt p u ∈ residues p B :=
    Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image.mpr ⟨u,hu,rfl⟩⟩
  have hs := hm (remAt p u) (Finset.mem_insert_of_mem (Finset.mem_union_right _ hr))
  obtain ⟨n,_,hval⟩ := (pseudo_exists p deg).choose_spec
  rw [remAt,dite_eq_left deg,hval x a h0,hval y b h1] at hs
  exact ((hh _ hu).pow n).cancel (pow_ne_zero _ hlc) hs

end

end StructureCompetition.RealProjection
