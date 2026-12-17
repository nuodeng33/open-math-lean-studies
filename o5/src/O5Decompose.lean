module

public import O5Peel
public import O5SimpleSubobject

@[expose] public section

/-! Character decomposition by repeatedly splitting off a least-dimensional
nonzero subobject. No complete table of irreducibles is assumed. -/
open CategoryTheory CategoryTheory.Limits
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
private theorem zero_of_rank_zero {V : FDRep ℂ G} (h : Module.finrank ℂ V = 0) : IsZero V := by
  let : Subsingleton V := Module.finrank_zero_iff.mp h
  apply (IsZero.iff_id_eq_zero V).mpr
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim (α:=V) _ _

omit [Fintype G] in
private theorem char_zero_of_rank_zero {V : FDRep ℂ G} (h : Module.finrank ℂ V = 0) :
    V.character = 0 := by
  let : Subsingleton V := Module.finrank_zero_iff.mp h
  funext g
  change LinearMap.trace ℂ V (V.ρ g) = 0
  rw [show V.ρ g = 0 from Subsingleton.elim _ _,map_zero]

theorem decompose (V : FDRep ℂ G) :
    ∃ L : List (FDRep ℂ G), (∀ W ∈ L, Simple W) ∧ (L.map FDRep.character).sum = V.character := by
  let P (n : ℕ) := ∀ V : FDRep ℂ G, Module.finrank ℂ V = n →
    ∃ L : List (FDRep ℂ G), (∀ W ∈ L, Simple W) ∧ (L.map FDRep.character).sum = V.character
  suffices h : ∀ n, P n from h _ V rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hv
    by_cases hn : n = 0
    · exact ⟨[],by simp,(char_zero_of_rank_zero (hv.trans hn)).symm⟩
    have hz : ¬ IsZero V := by
      intro H
      apply hn
      have h := (IsZero.iff_id_eq_zero V).mp H
      have : Subsingleton V := ⟨fun x y => by
        have hx : x = 0 := DFunLike.congr_fun (congrArg (fun g => g.hom.hom.hom) h) x
        have hy : y = 0 := DFunLike.congr_fun (congrArg (fun g => g.hom.hom.hom) h) y
        exact hx.trans hy.symm⟩
      exact hv.symm.trans (Module.finrank_zero_iff.mpr inferInstance)
    obtain ⟨S,hs,hSimple⟩ := exists_simple_subobject hz
    let W := (S : FDRep ℂ G)
    let : Simple W := hSimple
    let f : W ⟶ V := S.arrow
    have hf : f ≠ 0 := by
      intro H
      exact hs ((Subobject.mk_arrow S).symm.trans (Subobject.mk_eq_bot_iff_zero.mpr H))
    have : Nontrivial (W ⟶ V) := ⟨⟨f,0,hf⟩⟩
    have hpair : charPair V.character W.character ≠ 0 := by
      rw [charPair_rank]
      exact Nat.cast_ne_zero.mpr (ne_of_gt (Module.finrank_pos_iff.mpr inferInstance))
    obtain ⟨Z,hZ⟩ := peel V W hpair
    have hdimW : 0 < Module.finrank ℂ W := by
      by_contra! h
      let : Subsingleton W := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      apply hf
      apply Action.Hom.ext
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rw [show x = 0 from Subsingleton.elim (α:=W) _ _,map_zero,map_zero]
    have hdim' := congrFun hZ 1
    simp only [FDRep.char_one,Pi.sub_apply] at hdim'
    have hdim (Q : FDRep ℂ G) : ((Module.finrank ℂ Q : ℂ)).re = Module.finrank ℂ Q :=
      Complex.natCast_re _
    have hh := congrArg Complex.re hdim'
    simp only [Complex.sub_re,hdim] at hh
    have hZlt : Module.finrank ℂ Z < n := by
      have ht : (0:ℝ) < Module.finrank ℂ W := by exact_mod_cast hdimW
      have he : (Module.finrank ℂ V : ℝ) = n := by exact_mod_cast hv
      exact_mod_cast (show (Module.finrank ℂ Z : ℝ) < n by linarith)
    obtain ⟨L,hL,hCh⟩ := ih _ hZlt Z rfl
    refine ⟨W::L,?_,?_⟩
    · intro U hU
      rcases List.mem_cons.mp hU with rfl|hU
      · infer_instance
      · exact hL _ hU
    · rw [List.map_cons,List.sum_cons,hCh,hZ,add_sub_cancel]
end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.decompose
