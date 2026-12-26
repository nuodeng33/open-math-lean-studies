module

public import StructureCompetition.RealProjection.Projection

/-! Fixed pseudo-division and the one-pivot step. The sign transfer
uses the monograph's derivative-closed cells, specialization to lower
degree, and boundary lifting. The output guards here are given by
finite operations, with no choice of a projection witness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.RealProjection Polynomial Set Filter Topology
open scoped Polynomial Classical

namespace TensorFrontiers.Exact

variable {R : Type*} [CommRing R]

/-- Stop as soon as the degree drops below the divisor degree. -/
def prem (q : R[X]) : ℕ → R[X] → R[X]
  | 0, p => p
  | k+1, p => if p.natDegree < q.natDegree then p else prem q k (cancelTop p q)

variable {p q : R[X]} {x y : R →+* ℝ} {a b : ℝ}

theorem prem_spec (hq : 0 < q.natDegree) {k : ℕ} (hk : p.natDegree ≤ k) :
    (prem q k p).natDegree < q.natDegree ∧
      ∃ n : ℕ, ∀ (h : R →+* ℝ) (t : ℝ), value h t q = 0 →
        value h t (prem q k p) = h q.leadingCoeff ^ n * value h t p := by
  induction k generalizing p with
  | zero => exact ⟨hk.trans_lt hq, 0, by simp [prem]⟩
  | succ k ih =>
    rw [prem]
    split
    · exact ⟨by assumption, 0, by simp⟩
    · rename_i ht
      have hd := cancelTop_lt (le_of_not_gt ht) (hq.trans_le (le_of_not_gt ht))
      obtain ⟨hb, n, hn⟩ := ih (p := cancelTop p q) (by omega)
      refine ⟨hb, n+1, fun h t hq' => ?_⟩
      rw [hn h t hq', cancelTop_value hq', pow_succ, mul_assoc]

def residue (p q : R[X]) := if 0 < q.natDegree then prem q p.natDegree p else 0

def reduced (p : R[X]) (B : Finset R[X]) :=
  insert (shorten p) (B ∪ B.biUnion fun r => (cuts r).image (residue p))

variable {B : Finset R[X]}

theorem keep (p : R[X]) (B : Finset R[X]) : B ⊆ reduced p B :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

theorem reduced_mem (hp : 0 < p.natDegree) (hb : Below B p.natDegree)
    {v : R[X]} (hv : v ∈ reduced p B) : v ∈ B ∨ v.natDegree < p.natDegree := by
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact Or.inr (shorten_lt hp)
  rcases Finset.mem_union.mp hv with hv | hv
  · exact Or.inl hv
  obtain ⟨r, hr, he⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
  right
  unfold residue
  split
  · rename_i hn
    exact (prem_spec hn (le_refl p.natDegree)).1.trans_le ((cut_degree hu).trans (hb r hr))
  simpa using hp

theorem boundary_pivot (hl : Agrees (heads B) x y) (hm : Match (reduced p B) x a y b)
    (ht : Boundary B x a) : SameSign (value x a p) (value y b p) := by
  obtain ⟨r, hr, hn, hx⟩ := ht
  have hy := (hm r (keep _ _ hr)).zero.mp hx
  have hh := hl.leads hr
  obtain ⟨u, hu, _, hlc, hu1, hu2⟩ := hh.resolve.resolve_left (fun h => hn h.1)
  have h₁ : value x a u = 0 := by rw [value, hu1]; exact hx
  have h₂ : value y b u = 0 := by rw [value, hu2]; exact hy
  have pos : 0 < u.natDegree := by
    by_contra! h
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    apply hn
    rw [← hu1, he, Polynomial.map_C]
    rw [he, value, Polynomial.map_C, eval_C] at h₁
    rw [h₁, map_zero]
  have hres : residue p u ∈ reduced p B := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨r, hr, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩))
  have hs := hm _ hres
  obtain ⟨n, hv⟩ := (prem_spec pos (le_refl p.natDegree)).2
  rw [residue, ite_eq_left pos, hv x a h₁, hv y b h₂] at hs
  exact ((hh _ hu).pow n).cancel (pow_ne_zero _ hlc) hs

/-- A designated finite family of coefficient tests, as opposed to
an existential assertion about some family. -/
def Guards (S : Finset R) (B : Finset R[X]) : Prop :=
  ∀ x y : R →+* ℝ, Agrees S x y → ∀ a : ℝ, ∃ b : ℝ, Match B x a y b

theorem restore {S : Finset R} (hp : 0 < p.natDegree) (hf : Full B)
    (hd : derivative p ∈ B) (hs : Guards S (reduced p B)) :
    Guards (S ∪ heads (insert p B)) (insert p B) := by
  intro x y h a
  have hm := hs x y (h.mono Finset.subset_union_left)
  have hl : Agrees (heads (insert p B)) x y := h.mono Finset.subset_union_right
  have hlp := (hl.leads (Finset.mem_insert_self p B)).initial
  apply Extends.match_of
  by_cases hx : x p.leadingCoeff = 0
  · obtain ⟨z, hz⟩ := hm a
    refine ⟨z, hz.mono (keep _ _), ?_⟩
    have ht := hz (shorten p) (Finset.mem_insert_self _ _)
    simp only [value, shorten_map hx, shorten_map (hlp.zero.mp hx)] at ht
    exact ht
  have hz : (derivative p).map x ≠ 0 := by
    rw [← derivative_map, Ne, derivative_eq_zero, natDegree_map_of_leadingCoeff_ne_zero x hx]
    exact hp.ne'
  have hc : Control B p x y := by
    refine ⟨hf, hd, hz, ?_, ?_, ?_, ?_⟩
    · intro t
      obtain ⟨z, hh⟩ := hm t
      exact ⟨z, hh.mono (keep _ _)⟩
    · intro t ht
      obtain ⟨z, hh⟩ := hm t
      have ht' : Agrees (heads B) x y := by
        apply hl.mono
        intro r hr
        obtain ⟨q, hq, e⟩ := Finset.mem_biUnion.mp hr
        exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_insert_of_mem hq, e⟩
      exact ⟨z, hh.mono (keep _ _), boundary_pivot ht' hh ht⟩
    · exact hl.bot.mono fun _ hg => Extends.of_match hg
    exact hl.top.mono fun _ hg => Extends.of_match hg
  exact hc.lift a

end TensorFrontiers.Exact
