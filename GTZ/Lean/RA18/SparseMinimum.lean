module

public import RA18.SparseMinimumData

/-! Every failure of unrestricted real GTZ has a minimum-cost positive
obstruction at the least failing rank. Exterior quantifiers still range
over every finite row type, not just the bounded support. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {r : ℕ}

def Failing (r : ℕ) : Prop := 1 ≤ r ∧ ∃ t : ℝ, t < 1 ∧ Threshold r t

theorem failing_iff : Failing r ↔ 1 ≤ r ∧ ¬ Weighted r := by
  constructor
  · rintro ⟨hr,t,ht,n,A,w,hi,hp,hb,rfl⟩
    refine ⟨hr,fun h => ?_⟩
    obtain ⟨m,B,v,hl,hu,hB,hL,hv,ho,hc⟩ := compress_threshold hi hp ht hb
    have hs : SparseStrict r := sparse_iff_strict.mp (weighted_iff_sparse.mp h)
    have hlo : r < Fintype.card (Fin m) := by simpa using hl
    have hhi : Fintype.card (Fin m) ≤ r*(r+1)/2 := by simpa using hu
    obtain ⟨T,hT,he⟩ := hs hlo hhi B v hB hL hv (hc.trans_lt ht)
    obtain ⟨x,hx,hg⟩ := ho T hT
    exact (he x hx).not_ge (sub_nonpos.mp hg)
  rintro ⟨hr,h⟩
  rw [weighted_iff_sparse,sparse_iff_strict,SparseStrict] at h
  push Not at h
  obtain ⟨κ,_,_,_,A,w,hi,_,hw,ht,hb⟩ := h
  have hl : Obstructed A w := by
    intro S hs
    obtain ⟨x,hx,hg⟩ := hb S hs
    exact ⟨x,hx,sub_nonpos.mpr hg⟩
  exact ⟨hr,_,ht,threshold_of_lost hi hw hl⟩

theorem failing_exists (h : ¬ Original) : ∃ r : ℕ, Failing r := by
  rw [original_iff_weighted] at h
  push Not at h
  obtain ⟨r,hr,hw⟩ := h
  exact ⟨r,failing_iff.mpr ⟨hr,hw⟩⟩

/-- Data at the least failing rank, before adding contact information. -/
structure Extremal {n r : ℕ} (A : Frame n r) (w : Fin n → ℝ) : Prop where
  posRank : 1 ≤ r
  smaller : ∀ k : ℕ, 1 ≤ k → k < r → Weighted k
  lower : r < n
  upper : n ≤ r*(r+1)/2
  independent : LinearIndependent ℝ (moment A)
  budget : ∑ i, w i < 1
  minimum : Minimum A w

theorem minimum_exists (h : ¬ Original) :
    ∃ (r n : ℕ) (A : Frame n r) (w : Fin n → ℝ), Extremal A w := by
  classical
  have hx := failing_exists h
  let r := Nat.find hx
  have hr : Failing r := Nat.find_spec hx
  have hlow (k) (hk : 1 ≤ k) (hl : k < r) : Weighted k := by
    by_contra hn
    exact Nat.find_min hx hl (failing_iff.mpr ⟨hk,hn⟩)
  obtain ⟨hp,t,ht,n,A,w,hi,hw,hb,rfl⟩ := hr
  obtain ⟨u,hu,hv⟩ := costs_below hi hw ht hb
  obtain ⟨a,ha,hmin⟩ := (costs_compact r).exists_isMinOn ⟨u,hu⟩ continuous_id.continuousOn
  have ha' : a < 1 := lt_of_le_of_lt (hmin hu) (hv.trans_lt ht)
  obtain ⟨k,hk,hk',hc⟩ := threshold_of_cost ha
  have he : r ≤ k := Nat.find_min' hx ⟨hk,a,ha',hc⟩
  have hth : Threshold r a := (le_antisymm he hk').symm ▸ hc
  obtain ⟨m,B,v,hB,hv',hl,rfl⟩ := hth
  obtain ⟨p,C,z,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := compress_threshold hB hv' ha' hl
  refine ⟨r,p,C,z,hp,hlow,h₁,h₂,h₄,h₇.trans_lt ha',h₃,h₅,h₆,?_⟩
  intro κ _ F f hf hg ho
  rcases lt_or_ge (∑ j, f j) 1 with hs|hs
  · obtain ⟨c,hc',hy⟩ := costs_below hf hg hs ho
    exact h₇.trans ((hmin hc').trans hy)
  exact h₇.trans (ha'.le.trans hs)

theorem Extremal.failure {n : ℕ} {A : Frame n r} {w : Fin n → ℝ}
    (he : Extremal A w) : ¬ Original := by
  have hm := he.minimum
  have hf : Failing r := ⟨he.posRank,_,he.budget,threshold_of_lost hm.full hm.pos hm.lost⟩
  exact fun h => (failing_iff.mp hf).2 (weighted_of_original h he.posRank)

end RA18.Weight
