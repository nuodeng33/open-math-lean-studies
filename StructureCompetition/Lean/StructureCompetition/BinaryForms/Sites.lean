module

public import StructureCompetition.BinaryForms.Spacing

/-! Ordered representatives and signed samples of a regular projective grid. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]} {b s e : ℝ} {S : Finset ℝ} {w : ℝ → ℝ}

def node (k : ℕ) (s : ℝ) (j : ℕ) := s+j*step k

def sites (k : ℕ) (s : ℝ) := (Finset.range k).image (node k s)

theorem node_zero (k : ℕ) (s : ℝ) : node k s 0=s := by simp [node]

theorem node_last (hk : 0<k) (s : ℝ) : node k s k=s+π := by rw [node,turns hk]

theorem node_succ (k : ℕ) (s : ℝ) (j : ℕ) : node k s (j+1)=node k s j+step k := by
  rw [node,node,Nat.cast_add,Nat.cast_one]
  ring

theorem node_strict (hk : 0<k) (s : ℝ) : StrictMono (node k s) := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
    (step_positive hk)) _

theorem sites_card (hk : 0<k) (s : ℝ) : (sites k s).card=k := by
  rw [sites,Finset.card_image_of_injective _ (node_strict hk s).injective,Finset.card_range]

theorem node_mem {j : ℕ} (hj : j<k) (s : ℝ) : node k s j∈sites k s :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)

theorem node_location {j : ℕ} (hj : j<k) (s : ℝ) :
    node k s j∈Ioc (s-step k) (s-step k+π) := by
  have hk := Nat.zero_lt_of_lt hj
  have hl := (node_strict hk s).monotone (Nat.zero_le j)
  have hr := (node_strict hk s).monotone (show j+1≤k from hj)
  rw [node_zero] at hl
  rw [node_succ,node_last hk] at hr
  exact ⟨by linarith only [hl,step_positive hk],by linarith only [hr]⟩

theorem Support.nodes (h : Support d P S w) (hc : 3≤S.card) (hn : Nonconstant d P)
    (hp : Pattern d P S e) (hg : S.Nonempty) {j : ℕ} (hj : j<S.card) :
    node S.card (S.min' hg) j∈S ∧
      traceForm d P (node S.card (S.min' hg) j)=e^j*traceForm d P (S.min' hg) := by
  induction j with
  | zero => rw [node_zero,pow_zero,one_mul];exact ⟨S.min'_mem _,rfl⟩
  | succ j ih =>
    obtain ⟨x,hx⟩ := ih (by omega)
    have hw := (h.lift.spacing hc hn).1
    have ht : node S.card (S.min' hg) j < S.max' hg := by
      have hs := mul_lt_mul_of_pos_right (show (j:ℝ)<(S.card:ℝ)-1 by
        rw [lt_sub_iff_add_lt]; exact_mod_cast hj) (step_positive (Finset.card_pos.mpr hg))
      rw [node]
      linarith only [hs,gap_span hg hw]
    obtain ⟨y,hy⟩ := next_gap x (S.max'_mem hg) ht
    have he : node S.card (S.min' hg) (j+1)=y := by
      rw [node_succ]
      exact (eq_add_of_sub_eq' (hw _ hy)).symm
    have hv := hp.step _ hy
    dsimp only at hv
    rw [he,hv,hx,pow_succ']
    exact ⟨hy.right,by ring⟩

theorem Support.grid (h : Support d P S w) (hc : 3≤S.card) (hn : Nonconstant d P)
    (hp : Pattern d P S e) (hg : S.Nonempty) :
    S=sites S.card (S.min' hg) := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (sites_card (Finset.card_pos.mpr hg) _).ge
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact (h.nodes hc hn hp hg (Finset.mem_range.mp hj)).1

end
end StructureCompetition.BinaryForms
