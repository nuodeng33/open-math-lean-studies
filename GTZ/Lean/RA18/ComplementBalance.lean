module

public import RA18.ComplementRank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An obstruction on exactly twice the least failing rank has
independent outer products on both sides of the weighted pairing. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

theorem balanced_independent (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (ht : ∑ i, w i < 1) (hb : Obstructed A w)
    (hm : ∀ k, 1 ≤ k → k < r → Weighted k)
    (hc : Fintype.card ι = 2*r) : LinearIndependent ℝ (moment A) := by
  classical
  obtain ⟨S,v,_,hp,hs,he,hl⟩ := independent_support (moment A) univ w (fun i _ => hw i)
  have hv : ∀ i : S, 0 < v i.val := fun i => hp i.val i.property
  have hc' : ∑ i : S, v i.val < 1 := by
    change ∑ i ∈ S.attach, v i.val < 1
    rw [sum_attach]
    exact hs.trans_lt ht
  have h := obstructed_lower (cut_injective ha hw he) hv hc' (cut_obstructed he hb) hm
  rw [Fintype.card_coe,← hc] at h
  have hu : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ])
  subst S
  rwa [coe_univ,linearIndepOn_univ_iff] at hl

theorem Extremal.dual {A : Frame n r} {w : Fin n → ℝ} (he : Extremal A w)
    (hn : n=2*r) :
    ∃ B : Frame n r, Extremal B w ∧ Paired A B w ∧
      ∀ S : Finset (Fin n), S.card = r → (Wins A w S ↔ Wins B w Sᶜ) := by
  have h := he.minimum
  have hu := below_one h.pos he.budget
  have hc : r+r=Fintype.card (Fin n) := by rw [Fintype.card_fin,hn,two_mul]
  obtain ⟨B,hB,hh⟩ := paired_exists h.full h.pos hu hc
  have hb := hh.lost h.full hB h.pos hu hc h.lost
  have hi := balanced_independent hB h.pos he.budget hb he.smaller
    (by rw [Fintype.card_fin,hn])
  exact ⟨B,⟨he.posRank,he.smaller,he.lower,he.upper,hi,he.budget,
      ⟨hB,h.pos,hb,h.least⟩⟩,hh,fun S hS =>
    hh.win_iff h.full hB h.pos hu hS (by rw [card_compl,hS];omega)⟩

theorem obstruction_iff :
    ¬ Original ↔ ∃ (r n : ℕ) (A : Frame n r) (w : Fin n → ℝ),
    3 ≤ r ∧ 2*r ≤ n ∧ n ≤ r*(r+1)/2 ∧ Extremal A w ∧
    (n=2*r → ∃ B : Frame n r, Extremal B w ∧ Paired A B w ∧
      ∀ S : Finset (Fin n), S.card = r → (Wins A w S ↔ Wins B w Sᶜ)) ∧
    n ≤ (contacts A w).card ∧ ∀ i, r ≤ (contactsAt A w i).card := by
  constructor
  · intro h
    obtain ⟨r,n,A,w,he,hc,hi,_⟩ := failure_iff_contacts.mp h
    exact ⟨r,n,A,w,he.rank,he.size,he.upper,he,he.dual,hc,hi⟩
  rintro ⟨_,_,_,_,_,_,_,he,_⟩
  exact he.failure


theorem below_three (k : ℕ) (hp : 1 ≤ k) (hk : k < 3) : Weighted k := by
  rcases (show k=1 ∨ k=2 by omega) with h|h
  · exact h.symm ▸ weighted_one
  exact h.symm ▸ weighted_two

theorem triple_reduction :
    Weighted 3 ↔ ∀ (A : Frame 6 3) (w : Fin 6 → ℝ),
      Function.Injective A.mulVec → LinearIndependent ℝ (moment A) →
      (∀ i, 0 < w i) → ∑ i, w i < 1 → ¬ Obstructed A w := by
  constructor
  · intro h A w ha _ hw ht hb
    have ho : Failing 3 := ⟨by decide,_,ht,threshold_of_lost ha hw hb⟩
    exact (failing_iff.mp ho).2 h
  intro h
  by_contra hf
  obtain ⟨_,_,ht,n,A,w,ha,hw,hb,rfl⟩ := (failing_iff (r := 3)).mpr ⟨by decide,hf⟩
  obtain ⟨m,B,v,_,hu,hi,hl,hv,hB,hc⟩ := compress_threshold ha hw ht hb
  have ht' := hc.trans_lt ht
  have hh := obstructed_lower hi hv ht' hB below_three
  rw [Fintype.card_fin] at hh
  have he : m=6 := by omega
  subst m
  exact h B v hi hl hv ht' hB

end RA18.Weight
