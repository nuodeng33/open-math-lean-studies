module

public import RankCompetition.TR05.MultiMotions

/-!
Once every residual velocity is zero, independence of the simple
columns forces all coefficient derivatives to vanish.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

open Block
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
    {I K Q : Type} {D : Type} [AddCommGroup D] [Module ℝ D]


variable {J M R : Type} [DecidableEq J] {E : Chart M R} {C : Chart K Q}
    {H : Labels I} {P : Plan I J} {x z : I → K → ℝ}
    {y v : I → M → ℝ} {t : I → ℝ}

theorem finish (h : E.Silent C H y v x z t) (hy : Select E H P y)
    (hx : ∀ j, RowTest C H P j x) (h₀ : x H.b = 0) (h₁ : x H.a = 1)
    [Nonempty K] :
    (v H.a = 0 ∧ v H.b = 0 ∧ z H.a = 0 ∧ z H.b = 0 ∧ t H.b = 0) ∧
      ∀ i ∈ H.s, v i = 0 ∧ z i = 0 ∧ t i = 0 := by
  obtain ⟨ha,hb,hs⟩ := motions h hy hx h₀ h₁
  have hm : Apart (C.main (x H.b) (x H.a)) H.s (C.val ∘ x) := by
    apply scalar_apart (P.subset H P.a)
    rw [h₀,h₁]
    simpa [RowTest] using hx P.a
  have ht (q : R) :
      E.head H y v t q = 0 ∧ E.der (y H.b) (v H.b) q = 0 ∧
      ∀ i ∈ H.s, E.coeff y v t i q = 0 := by
    have hh := h q
    unfold Chart.Relation at hh
    rw [sum_eq_zero (s:=H.s)
      (f:=fun i => E.val (y i) q • C.der (x i) (z i))
      (fun i hi => by simp [hs i hi]),ha,hb] at hh
    obtain ⟨hz,ho⟩ := apart_iff.mp hm
      (E.head H y v t q,E.der (y H.b) (v H.b) q • x H.a,0) (fun i => E.coeff y v t i q) (by
        simpa [Chart.main] using hh)
    have hz' : E.der (y H.b) (v H.b) q • x H.a = 0 :=
      congrArg (fun w => w.2.1) hz
    obtain ⟨u⟩ := ‹Nonempty K›
    have he : E.der (y H.b) (v H.b) q = 0 := by simpa [h₁] using congrFun hz' u
    exact ⟨congrArg Prod.fst hz,he,ho⟩
  have hvb : v H.b = 0 := by
    ext i
    simpa using (ht (E.site i)).2.1
  have he : E.head H y v t = 0 := funext fun q => (ht q).1
  rw [Chart.head,hvb,Chart.hess_zero,add_zero] at he
  obtain ⟨htb,hva⟩ := E.tangent_kernel _ _ _ he
  refine ⟨⟨hva,hvb,ha,hb,htb⟩,?_⟩
  intro i hi
  have hi' : E.coeff y v t i = 0 := funext fun q => (ht q).2.2 i hi
  obtain ⟨hti,hvi⟩ := E.tangent_kernel _ _ _ hi'
  exact ⟨hvi,hs _ hi,hti⟩

end Growth
end RankCompetition.TR05.Group
