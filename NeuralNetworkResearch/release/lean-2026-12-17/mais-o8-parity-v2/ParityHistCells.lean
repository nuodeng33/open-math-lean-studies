import ParityHistSuffix
/-! Counterfactual ideal copies are defined by equality of final
coordinates, not by equality of incoming sign tests. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal Classical
variable {C ξ : ℝ} {P : Guard ι} {strip : ℝ → Set Plane} {T : Set ℝ}
  {v t : Base}

def cell (D : Dynamics ι) (P : Guard ι) (r : ℝ) (T : Set ℝ) (w : Fin n → ι) :=
  {v | v ∈ clean D w r ∧ (term D w r v).1 ∈ T ∧ keep D P w r v 0}

def copyCell (D : Dynamics ι) (P : Guard ι) (r : ℝ) (T : Set ℝ) (w : Fin n → ι) :=
  clean D w 0 ∩ term D w 0 ⁻¹' (term D w r '' cell D P r T w)

def stays (D : Dynamics ι) (P : Guard ι) (r : ℝ) (T : Set ℝ) (J : ℕ)
    (w : Fin n → ι) := copyCell D P r T w ∩ {v | keep D P w 0 v J}

def Room (D : Dynamics ι) (r : ℝ) (T : Set ℝ) :=
  r ∈ Icc 0 D.R ∧ ∀ s ∈ T, Icc (s - D.A*r^2) (s + D.A*r^2) ⊆ D.span

theorem ideal_t (L : Local D) (hv : v ∈ cell D P 0 T w) :
    v ∈ clean D w 0 ∧ v.1 ∈ T :=
  ⟨hv.1,by rw [← zero_long L hv.1 (Fin.last n)];exact hv.2.1⟩

theorem copy_t (L : Local D) (hv : t ∈ copyCell D P r T w) :
    t ∈ clean D w 0 ∧ t.1 ∈ T := by
  obtain ⟨v,hv',h⟩ := hv.2
  have hm := hv'.2.1
  rw [h] at hm
  exact ⟨hv.1,by rw [← zero_long L hv.1 (Fin.last n)]; exact hm⟩

theorem copy_image (L : Local D) (hk : 0 ≤ D.k) (P : Guard ι) (w : Fin n → ι)
    (r : ℝ) (T : Set ℝ) :
    term D w r '' cell D P r T w = term D w 0 '' copyCell D P r T w := by
  ext y
  constructor
  · intro he
    obtain ⟨v,hv,rfl⟩ := he
    have hh : term D w r v ∈ {u : Base | EndData D 0 u.1 u.2} := zero_end hv.1.2
    obtain ⟨z,hz,h⟩ := (bij_term L hk w 0).surjOn hh
    exact ⟨z,⟨hz,show term D w 0 z ∈ term D w r '' cell D P r T w from
      ⟨v,hv,h.symm⟩⟩,h⟩
  · rintro ⟨t,ht,rfl⟩
    exact ht.2

theorem copy_discard (L : Local D) (c : InverseControl D C ξ)
    (hc : GuardsClose D P C ξ strip) (h : t ∈ copyCell D P r T w) (J : ℕ) :
    t ∈ stays D P r T J w ∨ ∃ j : Fin n, J ≤ j.val ∧ mark D P strip w r t j := by
  obtain ⟨v,hv,hh⟩ := h.2
  exact (real_to_ideal L c hc hv.1 h.1 hh J
    (fun i _ => hv.2.2 i (Nat.zero_le _))).imp_left (fun hk => ⟨h,hk⟩)

theorem copy_upper_gate (L : Local D) (c : InverseControl D C ξ)
    (hc : GuardsClose D P C ξ strip) (h : t ∈ copyCell D P r T w) :
    t ∈ cell D P 0 T w ∨ ∃ j : Fin n, 0 ≤ j.val ∧ mark D P strip w r t j := by
  apply (copy_discard L c hc h 0).imp_left
  intro hs
  obtain ⟨v,hv,hh⟩ := h.2
  exact ⟨h.1,hh ▸ hv.2.1,hs.2⟩

theorem copy_lower_gate (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C ξ)
    (hc : GuardsClose D P C ξ strip) (hr : Room D r T) (h : t ∈ cell D P 0 T w) :
    t ∈ copyCell D P r T w ∨ ∃ j : Fin n, 0 ≤ j.val ∧ mark D P strip w r t j := by
  have he : EndData D r (term D w 0 t).1 (term D w 0 t).2 :=
    ⟨hr.1,h.1.2.hy,hr.2 _ h.2.1⟩
  have hv : term D w 0 t ∈ {u : Base | EndData D r u.1 u.2} := he
  obtain ⟨v,hv',hh⟩ := (bij_term L hk w r).surjOn hv
  exact (ideal_to_real L c hc hv' h.1 hh 0 h.2.2).imp_left
    (fun hw => ⟨h.1,v,⟨hv',hh.symm ▸ h.2.1,hw⟩,hh⟩)

end MAIS.CoinLine.Parity.History

