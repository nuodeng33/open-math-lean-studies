module

public import FixedXC.Packet
public import Mathlib.Data.Fintype.Pi

/-! An isolating family of subsets of the bands. This step is independent
of the entries or spacing of the rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

variable {t n k r m : ℕ} {S : Finset (Fin t)}

structure Masks (t r m : ℕ) where
  onBand : Fin m → Fin t → Bool
  isolate : ∀ S : Finset (Fin t), S.card ≤ r → ∀ b ∈ S, ∃ w,
    onBand w b = true ∧ ∀ j ∈ S, j ≠ b → onBand w j = false

namespace Masks

theorem words (t r h a : ℕ) (hh : 0 < h) (ht : t ≤ a^h) :
    Nonempty (Masks t r ((h*a)^r)) := by
  classical
  have hs : t ≤ Fintype.card (Fin h → Fin a) := by simpa using ht
  let F := (Fin.castLEEmb hs).trans (Fintype.equivFin _).symm.toEmbedding
  let e : (Fin r → Fin h × Fin a) ≃ Fin ((h*a)^r) :=
    Fintype.equivFinOfCardEq (by simp)
  let m (w : Fin ((h*a)^r)) (i : Fin t) :=
    decide (∀ x, F i (e.symm w x).1 = (e.symm w x).2)
  refine ⟨⟨m, fun S hc b hb => ?_⟩⟩
  have hi : Fintype.card S ≤ r := by simpa using hc
  let f := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hi)
  have ne : Nonempty S := ⟨⟨b,hb⟩⟩
  let g := Function.invFun f
  have hg (i : S) : g (f i) = i := Function.leftInverse_invFun f.injective i
  have sep (x : Fin r) : ∃ u : Fin h, (g x).val ≠ b → F (g x).val u ≠ F b u := by
    by_cases hx : (g x).val = b
    · exact ⟨⟨0,hh⟩,fun hne => False.elim (hne hx)⟩
    have hne : F (g x).val ≠ F b := F.injective.ne hx
    obtain ⟨u,hu⟩ := Function.ne_iff.mp hne
    exact ⟨u,fun _ => hu⟩
  choose u hu using sep
  refine ⟨e (fun x => (u x, F b (u x))),by simp [m],fun j hj hne => ?_⟩
  have diff := hu (f ⟨j,hj⟩)
  rw [hg] at diff
  simp only [m,Equiv.symm_apply_apply,decide_eq_false_iff_not]
  intro bad
  exact diff hne (bad (f ⟨j,hj⟩))

theorem changes (B : Bands n t k) {f : Fin n → Fin r} (hf : Monotone f) :
    (Finset.univ.filter (fun i => f (B.left i) < f (B.right i))).card ≤ r := by
  let S := Finset.univ.filter (fun i => f (B.left i) < f (B.right i))
  have hs : StrictMonoOn (fun i => f (B.left i)) S := by
    intro i hi j _ hij
    exact (Finset.mem_filter.mp hi).2.trans_le (hf (B.apart i j hij).le)
  have hb := Finset.card_image_of_injOn hs.injOn
  change S.card ≤ r
  rw [← hb]
  exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le

end Masks

end FixedXC
