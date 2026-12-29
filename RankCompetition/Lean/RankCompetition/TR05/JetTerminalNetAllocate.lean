module

public import RankCompetition.TR05.JetTerminalNetData

/-!
Allocate the surplus rows of the auxiliary grids without any pairwise overlap.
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

variable {T : Type} [Fintype T]

/-- Each receiver reads one common axis. Its other axes are private. -/
theorem allocate (n : T → ℕ) (hn : ∀ t, n t < a)
    (m : ℕ) (o : Fin a) (ho : m ≤ o.val)
    (hc : (∑ t, (a-n t-1)) + 1 = a-m) :
    ∃ (Q : T → Finset (Fin a)) (X : T → ℕ → Fin a),
      (∀ t, o ∈ Q t) ∧ (∀ t x, x ∈ Q t → m ≤ x.val) ∧
      (∀ t t' x, x ∈ Q t → x ∈ Q t' → x ≠ o → t=t') ∧
      (∀ t x, x ∉ Q t → ∃ p < n t, X t p = x) := by
  let J := (t : T) × Fin (a-n t-1)
  let e : Option J ≃ Fin (a-m) :=
    Fintype.equivOfCardEq (by simp [J,Fintype.card_sigma,hc])
  let w : Fin (a-m) := ⟨o.val-m,by omega⟩
  let g (p : Option J) : Fin a := ⟨m+(Equiv.swap (e none) w (e p)).val,by omega⟩
  have gi : Function.Injective g := by
    intro p q he
    have hv := congrArg Fin.val he
    simp only [g,Nat.add_right_inj] at hv
    exact e.injective ((Equiv.swap _ _).injective (Fin.ext hv))
  have h₀ : g none = o := by
    apply Fin.ext
    simp [g,w,Nat.add_sub_of_le ho]
  let Q (t : T) := insert o (univ.image (fun p : Fin (a-n t-1) => g (some ⟨t,p⟩)))
  have hq (t : T) : (Q t).card = a-n t := by
    have he : o ∉ univ.image (fun p : Fin (a-n t-1) => g (some ⟨t,p⟩)) := by
      rintro h
      obtain ⟨p,_,hp⟩ := mem_image.mp h
      cases gi (hp.trans h₀.symm)
    have hi : Function.Injective (fun p : Fin (a-n t-1) => g (some ⟨t,p⟩)) := by
      intro u v h
      exact eq_of_heq (Sigma.mk.inj (Option.some.inj (gi h))).2
    unfold Q
    rw [card_insert_of_notMem he,card_image_of_injective _ hi,
      card_univ,Fintype.card_fin]
    have := hn t
    omega
  let b (t : T) : Fin (n t) ≃ ↥((Q t)ᶜ) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_coe,card_compl,Fintype.card_fin,hq t]
      have := hn t
      omega)
  refine ⟨Q,fun t p => if h : p < n t then (b t ⟨p,h⟩).val else o,
    fun t => mem_insert_self ..,?_,?_,?_⟩
  · intro t x hx
    rcases mem_insert.mp hx with rfl | h
    · exact ho
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact Nat.le_add_right ..
  · intro t t' x h h' hx
    obtain ⟨p,_,e⟩ := mem_image.mp ((mem_insert.mp h).resolve_left hx)
    obtain ⟨q,_,e'⟩ := mem_image.mp ((mem_insert.mp h').resolve_left hx)
    exact congrArg Sigma.fst (Option.some.inj (gi (e.trans e'.symm)))
  intro t x hx
  obtain ⟨p,he⟩ := (b t).surjective ⟨x,mem_compl.mpr hx⟩
  exact ⟨p.val,p.isLt,by dsimp only;rw [dite_eq_left p.isLt]; exact congrArg Subtype.val he⟩

end Net

end Terminal

end RankCompetition.TR05.Jet
