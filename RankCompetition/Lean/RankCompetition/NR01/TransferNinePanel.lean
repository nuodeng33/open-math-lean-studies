module

public import RankCompetition.NR01.TransferNineTable
public import RankCompetition.NR01.GaleFlagIncidence

/-! For any three chosen labels, the other six give
coordinates on the ambient subspace. The three residual
coordinates vanish simultaneously exactly on it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice RankCompetition.NR01.Gale.Flag
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine.Signs

variable {V : Submodule ℝ E} {p : Equiv.Perm Label}

def delta (p : Equiv.Perm Label) (i : Label) : E := Pi.single (p.symm i) 1

lemma delta_apply (p : Equiv.Perm Label) (i j : Label) :
    delta p i j = if p j = i then 1 else 0 := by
  simp [delta,Pi.single_apply,Equiv.eq_symm_apply]

structure Panel (V : Submodule ℝ E) where
  f : E →ₗ[ℝ] ℝ
  g : E →ₗ[ℝ] ℝ
  h : E →ₗ[ℝ] ℝ
  inside : ∀ z, f z = 0 → g z = 0 → h z = 0 → z ∈ V

def minor (C : Panel V) (p : Equiv.Perm Label) (i j k : Label) : ℝ :=
  let x := delta p i
  let y := delta p j
  let z := delta p k
  C.f x*(C.g y*C.h z-C.g z*C.h y) - C.f y*(C.g x*C.h z-C.g z*C.h x) +
    C.f z*(C.g x*C.h y-C.g y*C.h x)

lemma normalized (g : General V) (p : Equiv.Perm Label) {a b c : Label}
    (hab : a < b) (hbc : b < c) : ∃ C : Panel V, 0 < minor C p a b c := by
  let S : Finset Label := {a,b,c}
  let T := (S.image p.symm)ᶜ
  have hc : T.card = 6 := by
    have hs : S.card = 3 := card_eq_three.mpr
      ⟨a,b,c,hab.ne,(hab.trans hbc).ne,hbc.ne,rfl⟩
    rw [card_compl,card_image_of_injective _ p.symm.injective,hs,Fintype.card_fin]
  let u := LinearEquiv.ofBijective (restr V T) (g T hc)
  let P := u.symm.toLinearMap.comp (evalOn Label T)
  let R := LinearMap.id - V.subtype.comp P
  have hz (x : E) (i : Label) (hi : i ∈ T) : R x i = 0 := by
    have he : restr V T (P x) = evalOn Label T x := u.apply_symm_apply _
    exact sub_eq_zero.mpr (congrFun he ⟨i,hi⟩).symm
  have ha (j : Label) (hj : j ∈ S) : R (delta p j) = delta p j := by
    have he : evalOn Label T (delta p j) = 0 := by
      funext i
      have hn : p i.val ≠ j := by
        intro he
        exact mem_compl.mp i.property (mem_image.mpr ⟨j,hj,p.symm_apply_eq.mpr he.symm⟩)
      exact (delta_apply p j i.val).trans (by simp [hn])
    have hu : P (delta p j) = 0 := by unfold P;rw [LinearMap.comp_apply,he,map_zero]
    change delta p j - V.subtype (P (delta p j)) = _
    rw [hu,map_zero,sub_zero]
  let f (i : Label) := (LinearMap.proj (p.symm i) : E →ₗ[ℝ] ℝ).comp R
  have key (x : E) (h₁ : f a x = 0) (h₂ : f b x = 0) (h₃ : f c x = 0) : x ∈ V := by
    have he : R x = 0 := by
      ext i
      by_cases hi : i ∈ T
      · exact hz x i hi
      have hm : i ∈ S.image p.symm :=
        not_not.mp (fun h => hi (mem_compl.mpr h))
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      simp only [S,mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact h₁
      · exact h₂
      exact h₃
    have hx : x = (P x).val := sub_eq_zero.mp he
    exact hx.symm ▸ (P x).property
  let C : Panel V := ⟨f a,f b,f c,key⟩
  have hh (i j : Label) (hj : j ∈ S) : f i (delta p j) = if i = j then 1 else 0 := by
    change R (delta p j) (p.symm i) = _
    rw [ha j hj,delta_apply,p.apply_symm_apply]
  refine ⟨C,?_⟩
  simp [minor,C,hh _ a (by simp [S]),hh _ b (by simp [S]),hh _ c (by simp [S]),
    hab.ne,hbc.ne,(hab.trans hbc).ne,hab.ne',hbc.ne',(hab.trans hbc).ne']

end RankCompetition.NR01.Odd.Nine.Signs
