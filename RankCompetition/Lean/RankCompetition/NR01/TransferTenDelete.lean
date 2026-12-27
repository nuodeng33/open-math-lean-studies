module

public import RankCompetition.NR01.TransferTenLift
public import RankCompetition.NR01.TransferTenRecover
public import RankCompetition.NR01.TransferTenPerturb

/-! Delete one constraint. Above a strict affine cut the resulting
nine-coordinate slice has exactly the active sets of the
original vertices not on the deleted facet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

structure Deletion (W : Submodule ℝ V10) (b : V10) (a : Fin 10) where
  U : Submodule ℝ V9
  c : V9
  f : V9 →ₗ[ℝ] ℝ
  h : ℝ
  gen : Generic U c
  ray : NoRay U
  dim : finrank ℝ U = 5
  correspond : ∀ S : Finset (Fin 9),
    (∃ x : Points W b, active x.val = S.image a.succAbove) ↔
      ∃ y : Points U c, active y.val = S ∧ h < f y.val

theorem Input.delete (H : Input W b) (a : Fin 10) : Nonempty (Deletion W b a) := by
  obtain ⟨f,hf⟩ := H.reader a
  obtain ⟨c,hc,hp,ht⟩ :=
    translate (reduced W b a) (crop a b) f (threshold b a f)
  refine ⟨⟨_,c,f,threshold b a f,hc,H.reduced_ray a,H.reduced_dim a,fun S => ?_⟩⟩
  constructor
  · rintro ⟨x,hx⟩
    have ha : a ∉ active x.val := hx.symm ▸ not_removed a S
    obtain ⟨z,hz,hf',hs,he⟩ := H.kept hf x ha
    have heq := image_injective Fin.succAbove_right_injective (he.trans hx)
    obtain ⟨y,hy,hh⟩ := ht.keep hp hz hf' hs
    exact ⟨y,hy.trans heq,hh⟩
  rintro ⟨y,rfl,hy⟩
  obtain ⟨z,hz,hs,hf'⟩ := ht.back hp hc y hy
  exact H.recover hf hz hf' hs ((hc.basis y.property).card.trans (H.reduced_dim a))

namespace Deletion
variable (R : Deletion W b a)

def minus := univ.filter (fun y : Points R.U R.c => R.f y.val ≤ R.h)

@[simp] lemma not_minus {y : Points R.U R.c} :
    y ∉ R.minus ↔ R.h < R.f y.val := by simp [minus]

lemma cardinal (y : Points R.U R.c) : (active y.val).card = 5 :=
  (R.gen.basis y.property).card.trans R.dim

lemma retained (x : Points W b) (hx : a ∉ active x.val) :
    ∃ y : Points R.U R.c, y ∉ R.minus ∧ active x.val = (active y.val).image a.succAbove := by
  have he := (image_active hx).symm
  obtain ⟨y,hy,hf⟩ := (R.correspond _).mp ⟨x,he⟩
  exact ⟨y,R.not_minus.mpr hf,by rw [hy];exact he⟩

lemma up (y : Points R.U R.c) (hy : y ∉ R.minus) :
    ∃ x : Points W b, active x.val = (active y.val).image a.succAbove :=
  (R.correspond _).mpr ⟨y,rfl,R.not_minus.mp hy⟩

end Deletion

end RankCompetition.NR01.Odd.Ten.CapGeometry
