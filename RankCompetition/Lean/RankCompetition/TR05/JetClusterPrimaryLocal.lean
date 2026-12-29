module

public import RankCompetition.TR05.JetClusterPrimaryData

/-!
At a fixed receiver each other label uses one left coordinate. The remaining
coordinate reads the radial list of the receiver itself.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.Primary

open Circuit

variable {T : Type} {a b k : ℕ} {n : T → ℕ} {t : T}
    (Y : Label n ↪ Fin b) (e : Option (Other n t) ↪ Fin a)

def trial (i : Label n) : Fin a → ℝ :=
  if h : i.1 ≠ t then basisPoint (e (some ⟨i,h⟩))
  else if i.2.val = 0 then basisPoint (e none) else 0

variable (he : ∀ i, (e i).val < k)

include he in
theorem trial_left (s : T) {p : ℕ} (hp : p < n s) :
    dx (seed k Y (trial e) s) p = trial e ⟨s,⟨p,hp⟩⟩ := by
  funext x
  rw [left _ _ _ _ hp]
  split
  · rfl
  · rename_i hx
    have h (i : Option (Other n t)) : basisPoint (e i) x = 0 := by
      have hn : x ≠ e i := by
        intro h'
        rw [h'] at hx
        exact hx (he i)
      simp [basisPoint,hn]
    unfold trial
    split_ifs <;> simp [h]

include he in
theorem trial_radial (hn : 0 < n t) (q : Fin (n t)) :
    line (seed k Y (trial e) t) q.val = unitCell (e none) (Y ⟨t,q⟩) := by
  rw [convolution,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · rw [trial_left Y e he _ hn,Nat.sub_zero,right _ _ _ _ q.isLt]
    simpa [trial] using at_cell (e none) (Y ⟨t,q⟩)
  intro p hp hn
  have := mem_range.mp hp
  rw [trial_left Y e he _ (by omega : p < n t)]
  funext v
  simp [trial,hn,outer]

include he in
theorem trial_packet (hn : 0 < n t) (z : Slot n t) :
    packet k Y t (trial e) z = unitCell (e z.1) (Y ⟨t,z.2⟩) := by
  rcases z with ⟨_ | i,q⟩
  · exact trial_radial Y e he hn q
  · rw [packet,trial_left Y e he _ i.val.2.isLt,right _ _ _ _ q.isLt]
    simpa [trial,i.property] using at_cell (e (some i)) (Y ⟨t,q⟩)

variable [Fintype T]

include he in
theorem trial_independent (ht : 0 < n t) :
    LinearIndependent ℝ (packet k Y t (trial e)) := by
  let coord (z : Slot n t) := (e z.1,Y ⟨t,z.2⟩)
  have hi : Function.Injective coord := by
    intro u v h
    have hq := Y.injective (congrArg Prod.snd h)
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (eq_of_heq (Sigma.mk.inj hq).2)
  rw [Fintype.linearIndependent_iff]
  intro f h z
  have hd := congrFun h (coord z)
  rw [Finset.sum_apply,sum_eq_single_of_mem z (mem_univ z)] at hd
  · simpa [trial_packet Y e he ht,coord,unitCell] using hd
  intro i _ hn
  have hne : coord z ≠ (e i.1,Y ⟨t,i.2⟩) := hi.ne hn.symm
  simp [trial_packet Y e he ht,unitCell,hne]

def columns (k : ℕ) (Y : Label n ↪ Fin b) (t : T) (X : Input n a) :
    Space (Fin a) (Fin b) := Submodule.span ℝ (Set.range (packet k Y t X))

def load (n : T → ℕ) (t : T) : ℕ := ((∑ s,n s)-n t+1)*n t

theorem together (hn : ∀ t, 0 < n t) (hk : k ≤ a) (hm : ∀ t, (∑ s,n s)+1 ≤ k+n t) :
    ∃ X : Input n a, ∀ t, load n t ≤ finrank ℝ (columns k Y t X) := by
  apply common
  intro t
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Other n t)) ≤ Fintype.card (Fin k) by
      rw [other_card,Fintype.card_fin]
      have := hm t
      have ht := single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ t)
      omega)
  let e := f.trans (Fin.castLEEmb hk)
  have he : ∀ i, (e i).val < k := fun i => (f i).isLt
  refine ⟨trial e,?_⟩
  have h : columns k Y t (trial e) ≤ firm (columns k Y t) (trial e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact ⟨_,packet_poly k Y t z,rfl,fun X => Submodule.subset_span ⟨z,rfl⟩⟩
  apply le_trans _ (Submodule.finrank_mono h)
  rw [columns,finrank_span_eq_card (trial_independent Y e he (hn t)),Fintype.card_prod,
    other_card,Fintype.card_fin]
  exact le_rfl

end RankCompetition.TR05.Jet.Cluster.Primary
