import PgEnd

namespace Crown
open Equiv Equiv.Perm

variable {A B : Type} [DecidableEq A] [Fintype A]

def cut (G : Subgroup (Perm (A × B))) (W : Finset A) : Subgroup (Perm (W × B)) where
  carrier := {h | ∃ g ∈ G, Rest g Wᶜ ∧
    ∀ z : W × B, g (z.1.val,z.2) = ((h z).1.val,(h z).2)}
  one_mem' := ⟨1,G.one_mem,fun _ _ => rfl,fun _ => rfl⟩
  mul_mem' := by
    rintro u v ⟨g,hg,gr,gw⟩ ⟨h,hh,hr,hw⟩
    refine ⟨g*h,G.mul_mem hg hh,gr.mul hr,?_⟩
    intro z
    rw [Perm.mul_apply, hw, gw]
    rfl
  inv_mem' := by
    rintro u ⟨g,hg,gr,gw⟩
    refine ⟨g⁻¹, G.inv_mem hg, gr.inv, ?_⟩
    intro z
    apply g.injective
    rw [gw]
    simp

variable {W : Finset A} {s : Perm W} {g : Perm (A × B)}

def restrictTo (h : Lifts (ofSubtype s) g) : Perm (W × B) where
  toFun z := (s z.1, (g (z.1.val,z.2)).2)
  invFun z := (s⁻¹ z.1, (g⁻¹ (z.1.val,z.2)).2)
  left_inv z := by
    have he : (g (z.1.val,z.2)).1 = (s z.1).val := by
      rw [h]
      exact ofSubtype_apply_of_mem s z.1.property
    simp only [he.symm]
    simp
  right_inv z := by
    have he : (g⁻¹ (z.1.val,z.2)).1 = (s⁻¹ z.1).val := by
      rw [h.inv, ← map_inv]
      exact ofSubtype_apply_of_mem _ z.1.property
    simp only [he.symm]
    simp

variable [DecidableEq B] [Fintype B] {G : Subgroup (Perm (A × B))}

def parcel (G : Subgroup (Perm (A × B))) (W : Finset A) : Prop :=
  ∀ s ∈ alternatingGroup W, ∃ g ∈ G, Lifts (ofSubtype s) g

theorem cut_full (hG : parcel G W)
    (hw : 5 ≤ W.card) (hb : Fintype.card B < W.card) : Full (cut G W) := by
  have := alternatingGroup.isSimpleGroup (α := W)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact hw)
  let π : alternatingGroup W →* Perm A := ofSubtype.comp (alternatingGroup W).subtype
  have all : ∀ t, ∃ g ∈ G, Lifts (π t) g := fun t => hG _ t.property
  intro s hs
  obtain ⟨g,hg,gs,gr⟩ := outside_all all
    (more_even (A := W) (by simpa) (by simpa)) Wᶜ
    (fun i hi _ => ofSubtype_apply_of_not_mem _ (Finset.mem_compl.mp hi)) ⟨s,hs⟩
  change Lifts (ofSubtype s) g at gs
  refine ⟨restrictTo gs,⟨g,hg,gr,?_⟩,fun _ => rfl⟩
  intro z
  apply Prod.ext
  · rw [gs]
    exact ofSubtype_apply_of_mem s z.1.property
  rfl

end Crown
