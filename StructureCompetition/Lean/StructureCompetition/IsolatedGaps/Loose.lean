module

public import StructureCompetition.IsolatedGaps.Definable

/-! A deliberately coarse charge for arbitrary extensions from low-parameter true program spaces. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def fees : ℕ → ℕ → ℕ
  | 0,r => r
  | n+1,r => 2*r + fees n (r+1)

lemma fees_mono (n : ℕ) {a b : ℕ} (he : a ≤ b) : fees n a ≤ fees n b := by
  induction n generalizing a b with
  | zero => exact he
  | succ n ih =>
    rw [fees,fees]
    exact Nat.add_le_add (by omega) (ih (by omega))

variable {V W : Reg} {p q : ℝ[X]} {D : Finset ℕ} {k : ℕ}

lemma record_element {s : Finset ℝ} {e : ℕ → ℝ[X]} (h : GateRows V D e)
    (hr : Recorded s D e) (hp : p ∈ V) :
    Known (recordRows s D p) p :=
  (hr.mono (incl_record ..)).recover h hp (fun _ hi => record_known _ _ hi)

lemma loose_gate (h : Funded V D k) (hp : p ∈ V) (hq : q ∈ V) :
    ∃ F : Finset ℕ, F.card ≤ D.card+1 ∧ Funded (augment V (p*q)) F (k+2*D.card) := by
  obtain ⟨e,s,hg,hr,hs⟩ := h
  by_cases hm : p*q ∈ V
  · rw [show augment V (p*q) = V from le_antisymm (augment_le le_rfl hm) le_sup_left]
    exact ⟨D,by omega,e,s,hg,hr,by omega⟩
  let u := recordRows s D p
  let t := recordRows u D q
  have h₁ : s ⊆ u := incl_record ..
  have h₂ : u ⊆ t := incl_record ..
  have ha := (record_element hg hr hp).mono h₂
  have hb := record_element hg (hr.mono h₁) hq
  obtain ⟨d,hd,ht⟩ := record_new hg (hr.mono (h₁.trans h₂)) hm (ha.mul hb) rfl
  have hu : u.card ≤ s.card+D.card := record_size ..
  have hv : t.card ≤ u.card+D.card := record_size ..
  exact ⟨_,Finset.card_insert_le ..,d,t,hd,ht,by omega⟩

theorem loose_extension (n : ℕ) (h : Funded V D k) (ho : Output V n p) :
    ∃ s : Finset ℝ, Known s p ∧ s.card ≤ k + fees n D.card := by
  obtain ⟨W,hw,hp⟩ := ho
  induction n generalizing V D k with
  | zero =>
    cases hw
    obtain ⟨e,s,hg,hr,hs⟩ := h
    exact ⟨_,record_element hg hr hp,(record_size ..).trans (Nat.add_le_add_right hs _)⟩
  | succ n ih =>
    obtain ⟨f,hf,g,hg,hs⟩ := program_first_gate hw
    obtain ⟨F,hf',ht⟩ := loose_gate h hf hg
    obtain ⟨s,hs',hb⟩ := ih ht hs
    have := fees_mono n hf'
    rw [fees]
    exact ⟨s,hs',by omega⟩

end

end StructureCompetition.IsolatedGaps
