module

public import LogRank.GradeAdvance
public import LogRank.GradeEnd

/-! An active fresh letter uses an active old word and a column from the fixed support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable [Fintype Z] (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (γ β : ℝ)
    (R : X → Matrix (Key Z d) (Key Z d) ℝ) (S : ℝ) (x : X)

theorem live_term {v : Key Z d → ℝ} (hv : v ∈ space z x) (a : Key Z d) (hv' : v a ≠ 0) :
    ∀ l ∈ a.val, Active z l := by
  by_contra hn
  have ha : a ∉ Set.range (wordInclusion z d) := by
    rintro ⟨p,rfl⟩
    apply hn
    intro l hl
    obtain ⟨l',_,rfl⟩ := List.mem_map.mp hl
    exact l'.property
  apply hv'
  clear hv'
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact inactive_word z a ha x i
  | zero => rfl
  | add v u _ _ hv hu => rw [Pi.add_apply,hv,hu,add_zero]
  | smul c v _ hv => rw [Pi.smul_apply,hv,smul_zero]

omit [Fintype Z] in
theorem active_smul {a : Z} {q : ℝ} (h : Active (q • z) a) : Active z a := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun he => hi (by simp [he])⟩

theorem live_fresh (T : Finset (Key Z d))
    (hs : ∀ x i p, p ∉ T → R x i p = 0) (p a : Key Z d)
    (h : Active (enlarge w G z γ β R S) (.inr (p,a))) :
    p ∈ T ∧ a ≠ empty Z d ∧ wt w a ≤ G ∧ ∀ l ∈ a.val, Active z l := by
  obtain ⟨i,hi⟩ := h
  have hp : low w G ((probes w G z γ β R i).col p) a ≠ 0 :=
    fun he => hi (show S * _ = (0:ℝ) from mul_eq_zero_of_right S he)
  have ha : wt w a ≤ G := le_of_not_gt fun h => hp (low_low _ _ _ _ h)
  rw [low_eq w G _ ha] at hp
  obtain ⟨⟨v,hv,he⟩,h0⟩ := probes_pos w G z γ β R i p
  refine ⟨?_,fun h => hp (h.symm ▸ h0),ha,?_⟩
  · by_contra ht
    have hR : (R i).col p = 0 := funext fun j => hs i j p ht
    change (F₀ w G (γ • β • z) i *ᵥ (R i).col p) a ≠ 0 at hp
    rw [hR,mulVec_zero] at hp
    exact hp rfl
  rw [he a ha] at hp
  intro l hl
  exact active_smul z (active_smul (β • z) (live_term (γ • β • z) i hv a hp l hl))

theorem width_grow {C M : ℕ} (T : Finset (Key Z d))
    (hw : RangeOK w G) (hg : 1 ≤ G) (hb : 2 ≤ b) (hc : Width b C w z)
    (ht : T.card ≤ b^M) (hs : ∀ i l p, p ∉ T → R i l p = 0) :
    Width b (C+M+6) (next w G) (enlarge w G z γ β R S) :=
  width_next hw hg hb hc ht (fun _ ha => active_smul z (q := β) ha)
    (live_fresh w G z γ β R S T hs)

end LogRank.Grade
