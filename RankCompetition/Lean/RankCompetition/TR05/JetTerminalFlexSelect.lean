module

public import RankCompetition.TR05.JetTerminalFlexFixed

/-!
Install compatible primary and passive data without changing any selected line.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
variable [Fintype I] {D : Net I} {i : I} {Q : ↥(D.F i) → Finset (Fin a)}
   {X : ↥(D.F i) → ℕ → Fin a}

def needs (Q : ↥(D.F i) → Finset (Fin a)) (s : I) : Finset (Fin a) :=
  if h : s∈D.F i then (Q ⟨s,h⟩)ᶜ else ∅

omit [Fintype I] in
theorem needs_size (hx : ∀ s x, x ∉ Q s → ∃ p<D.n s.val, X s p = x) (s : I) :
    (needs Q s).card ≤ D.n s := by
  by_cases he : s∈D.F i
  · have hl : needs Q s ⊆ (range (D.n s)).image (X ⟨s,he⟩) := by
      intro x h
      rw [needs,dite_eq_left he,mem_compl] at h
      obtain ⟨p,hp,hx⟩ := hx _ _ h
      exact mem_image.mpr ⟨p,mem_range.mpr hp,hx⟩
    exact (card_le_card hl).trans (card_image_le.trans_eq (card_range _))
  simp [needs,he]

def installed (X : ↥(D.F i) → ℕ → Fin a) (ha : 0<a) (s : I) :=
  if h : s∈D.F i then X ⟨s,h⟩ else fun _ => (⟨0,ha⟩ : Fin a)

theorem Flexible.select (H : D.Flexible a b r)
    {w v : Seed (Fin a) (Fin b)} {Y : ↥(D.inputs i) → ℕ → Fin b}
    {t : I → Seed (Fin a) (Fin b)}
    (hx : ∀ s x, x ∉ Q s → ∃ p<D.n s.val, X s p = x)
    (ht : ∀ s∈(D.busy i)ᶜ, Contains (t s) (D.n s) (needs Q s)) :
    ∃ z, D.Fixed i w v Y Q z ∧ (∀ s∈(D.busy i)ᶜ, z s=t s) := by
  have ha : 0<a := (H.pos i).trans (H.small i)
  let z (s : I) := if h : s∈D.inputs i then
    sample (installed X ha s) (Y ⟨s,h⟩) (D.n s)
    else if s=i then w else if s=D.f i then v else t s
  have hi : i∉D.inputs i := fun h => H.other i (mem_filter.mp h).2
  have hj : D.f i∉D.inputs i := fun h => H.own _ (mem_filter.mp h).2
  have hp (s) (hs : s∈(D.busy i)ᶜ) : z s=t s := by
    simp only [mem_compl,busy,mem_insert,not_or] at hs
    simp [z,hs.1,hs.2.1,hs.2.2]
  refine ⟨z,⟨by simp [z,hi],by simp [z,hj,H.diff i],?_,?_⟩,hp⟩
  · intro s p hl
    rw [show z s.val = sample (installed X ha s.val) (Y s) (D.n s.val) by simp [z,s.property]]
    exact read_y _ _ hl
  intro s
  by_cases he : s.val∈D.inputs i
  · intro x h
    obtain ⟨p,hp',he'⟩ := hx s x (mem_compl.mp h)
    apply Submodule.subset_span
    exact ⟨p,hp',by rw [show z s.val = sample (X s) (Y ⟨s.val,he⟩) (D.n s.val) by
      simp [z,he,installed,s.property],read_x _ _ hp',he']⟩
  have hsi : s.val ≠ i := by intro e;exact H.own i (by have h' := s.property; rw [e] at h'; exact h')
  have hsj : s.val ≠ D.f i := by intro e;exact H.other i (by have h' := s.property; rw [e] at h'; exact h')
  have hs : s.val∈(D.busy i)ᶜ := by simp [busy,hsi,hsj,he]
  rw [hp _ hs]
  simpa only [needs,dite_eq_left s.property] using ht _ hs

end Net

end Terminal

end RankCompetition.TR05.Jet
