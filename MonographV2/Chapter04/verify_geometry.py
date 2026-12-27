"""Verify the ordered, reversible assembly of the physical proof files."""
from hashlib import sha256
import json
import re

HEADER = re.compile(r"\A(?:(?:module|(?:public )?import [\w.]+)[ \t]*\n|[ \t]*\n)+")
IMPORT = re.compile(r"(?m)^(?:public )?import ([\w.]+)")
IDENT = re.compile(r"[\w]+(?:\.[\w]+)*")
FORBIDDEN = re.compile(r"(?m)^\s*(?:public |private |meta )*import\s")
DUP = re.compile(r"(?m)^(?:private |public |noncomputable )*(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([^\s(:]+)")


BRIDGES = {
    "BRegularDivisorChartBridge": '''
-- The next source repeats a theorem already imported from M028.
namespace Ch4RecordedZeroAction
open MultiplicationBudget.DropUnion hiding affineSpaceProj_zero_Gr8
''',
    "DropUnion.BCenteredZeroAction": '''
end Ch4RecordedZeroAction
''',
    "DropUnion.PolynomialFiber33": '''
-- An earlier source group retained this theorem under a suffixed name.
public section
namespace MultiplicationBudget.DropUnion
theorem polynomial_input_independent33 (F : PolynomialFamily33) (w : Fin 33 → ℝ)
    (h : AlgebraicIndependent ℚ (fun k => MvPolynomial.aeval w (F k))) :
    AlgebraicIndependent ℚ w :=
  polynomial_input_independent33_legacyResidual F w h
#print axioms polynomial_input_independent33
end MultiplicationBudget.DropUnion
end
'''
}


def require(ok, context):
    if not ok:
        raise ValueError(context)


def digest(b):
    return sha256(b).hexdigest()



def check_zero_action(groups, originals):
    """Only the second byte-identical declaration may be wrapped."""
    first = "DropUnion.BCenteredActualDensity"
    second = "DropUnion.BCenteredZeroAction"
    require(first in groups["Ch4Geom.M028"]["spans"], "zero action source")
    names = list(groups["Ch4Geom.M054"]["spans"])
    require(names[2:4] == ["BRegularDivisorChartBridge", second], "zero action wrapper scope")
    path = ["Ch4Geom.M054", "Ch4Geom.M042", "Ch4Geom.M035", "Ch4Geom.M029", "Ch4Geom.M028"]
    require(all(groups[k]["module"] for k in path), "zero action module visibility")
    for src, dep in zip(path, path[1:]):
        require(dep in groups[src]["imports"], "original zero action unavailable")
    signature = "lemma affineSpaceProj_zero_Gr8 {P:Mat33} (hP:P∈Gr8) : affineSpaceProj 0 P=P := by".encode()
    expected = {
        first: "b9ba1ef131758d27c324319fe21a33a565002010de2958845387eac790fb62e1",
        second: "9fb271ab864f4efd80b0645b7adfae1f9ffe2c9dace46c81710cb6584da23bf9",
    }
    occurrences = []
    for name, identity in expected.items():
        raw = originals[name]
        require(raw.count(signature) == 1, "zero action signature")
        start = raw.index(signature)
        end = raw.index(b"\n\n", start)
        fragment = raw[start:end]
        require(fragment.split(b"\n", 1)[0] == signature, "zero action statement")
        require(digest(fragment.split(b"\n", 1)[1]) ==
                "8cef78b21a8038daee3a9116b32db44c7ab47bb87f84a7170ea6932cce86cc31",
                "zero action proof body")
        require(digest(fragment) == "4c7ea65708768863c182a89dfcc920d6c84ba5844dd4e62afb4b6ebbc0c690af",
                "zero action declaration")
        require(digest(raw) == identity, "zero action original source")
        occurrences.append(fragment)
    require(occurrences[0] == occurrences[1], "unequal zero actions")


# The specialization proof in this one input consumed over 14 GiB when
# replayed. Abstracting the basis before evaluating it keeps the exported
# statement unchanged. Reconstruct the original body for the archive.
ORIGINAL_CENTER = """  unfold bProjectorCenter
  exact (((continuous_apply (3:Fin 33)).continuousAt.comp ((continuous_apply (3:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt h))).neg).div_const 4""".encode()
CHECKED_CENTER = """  have step : ∀ f : Mat33 → Fin 8 → E32, ContinuousAt f P →
      ContinuousAt (fun Q : Mat33 => -(f Q 3 3) / 4) P := by
    intro f hf
    have row : ContinuousAt (fun Q : Mat33 => f Q 3) P :=
      (continuous_apply (3 : Fin 8)).continuousAt.comp hf
    have slot : ContinuousAt (fun Q : Mat33 => f Q 3 3) P :=
      (continuous_apply (3 : Fin 33)).continuousAt.comp row
    exact slot.neg.div_const 4
  exact step bCanonicalBasis (bCanonicalBasis_continuousAt h)""".encode()
CENTER_INPUT = "DropUnion.BCanonicalPrefixRecovery"
CENTER_SHA = "376212d7140ce278324290fe7c23dddf4d0ab787824b567c461685d5c6c85622"


# This theorem compares the first six coordinates of three polynomial
# bases. Keep the last two polynomials abstract in the comparison lemma.
ORIGINAL_PREFIX = """  cases t <;> fin_cases j <;> first | rfl | norm_num at hj""".encode()
CHECKED_PREFIX = """  let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with
    | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f
  have same (a b c d e f g h : ℝ[X]) : rows a b c d e f j = rows a b c d g h j := by
    fin_cases j <;> first | rfl | norm_num at hj
  let a : ℝ[X] := X * X
  let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3
  let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3
  let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *
    (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)
  have rep (s : Rank32.Shape) :
      ∃ e f, normPolyBasis25 s u = rows a B C8 D12 e f := by
    cases s
    · let E16 : ℝ[X] := (B + C (u 9) * X + C (u 10) * a) *
        (D12 + C (u 11) * X + C (u 12) * a + C (u 13) * B + C (u 14) * C8)
      let F32 : ℝ[X] :=
        (E16 + C (u 15) * X + C (u 16) * a + C (u 17) * B + C (u 18) * C8 + C (u 19) * D12) *
        (E16 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
      exact ⟨E16,F32,rfl⟩
    · let E20 : ℝ[X] := (C8 + C (u 9) * X + C (u 10) * a + C (u 11) * B) *
        (D12 + C (u 12) * X + C (u 13) * a + C (u 14) * B + C (u 15) * C8)
      let F32 : ℝ[X] := (D12 + C (u 16) * X + C (u 17) * a + C (u 18) * B + C (u 19) * C8) *
        (E20 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
      exact ⟨E20,F32,rfl⟩
    · let E24 : ℝ[X] := (D12 + C (u 9) * X + C (u 10) * a + C (u 11) * B + C (u 12) * C8) *
        (D12 + C (u 13) * X + C (u 14) * a + C (u 15) * B + C (u 16) * C8)
      let F32 : ℝ[X] := (C8 + C (u 17) * X + C (u 18) * a + C (u 19) * B) *
        (E24 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
      exact ⟨E24,F32,rfl⟩
  obtain ⟨e,f,h⟩ := rep t
  obtain ⟨g,i,h'⟩ := rep .product20
  exact (congrFun h j).trans ((same a B C8 D12 e f g i).trans (congrFun h' j).symm)""".encode()
PREFIX_INPUT = "DropUnion.BCanonicalCrossPrefix"
PREFIX_SHA = "2aae8e20ae26b6cb85218282d36d390b067c4a36123bdf164a53790047837c3c"


SEAM_INPUT = "BGeneralSeamFinite"
SEAM_SHA = "c130242f73965f0be73ad04117b603f015df637186cf134d79a8e861b40d3f74"
SEAM_PROOFS = [
    ("  fin_cases i <;> rfl".encode(),
     "  have same (a b : Fin 25 → ℝ)\n      (h0 : a 0=b 0) (h1 : a 1=b 1) (h2 : a 2=b 2)\n      (h3 : a 3=b 3) (h4 : a 4=b 4) (h5 : a 5=b 5)\n      (h6 : a 6=b 6) (h7 : a 7=b 7) (h8 : a 8=b 8) :\n      normBasis6 .product20 a=normBasis6 .product20 b := by\n    simp only [normBasis6,normT_eq,normH_eq,normQ_eq,normS_eq,normX_eq,\n      h0,h1,h2,h3,h4,h5,h6,h7,h8]\n  exact congrFun (same (genSeamFiniteNorm p ρ s x τ v w c) (genBPrefix p)\n    rfl rfl rfl rfl rfl rfl rfl rfl rfl) i".encode()),
    ("  have he : normX .product20 a=normX .product20 (genBPrefix p) := rfl\n  have hs : normS .product20 a=normS .product20 (genBPrefix p) := rfl\n  have hq : normQ .product20 a=normQ .product20 (genBPrefix p) := rfl\n  have hh : normH .product20 a=normH .product20 (genBPrefix p) := rfl\n  have ht : normT .product20 a=normT .product20 (genBPrefix p) := rfl\n".encode(),
     "  have he : normX .product20 a=normX .product20 (genBPrefix p) :=\n    genSeamFinite_prefix_basis p ρ s x τ v w c 1\n  have hs : normS .product20 a=normS .product20 (genBPrefix p) :=\n    genSeamFinite_prefix_basis p ρ s x τ v w c 2\n  have hq : normQ .product20 a=normQ .product20 (genBPrefix p) :=\n    genSeamFinite_prefix_basis p ρ s x τ v w c 3\n  have hh : normH .product20 a=normH .product20 (genBPrefix p) :=\n    genSeamFinite_prefix_basis p ρ s x τ v w c 4\n  have ht : normT .product20 a=normT .product20 (genBPrefix p) :=\n    genSeamFinite_prefix_basis p ρ s x τ v w c 5\n".encode()),
]


def seam_changes(data):
    return [{"begin": data.find(checked), "old": digest(old), "checked": digest(checked)}
            for old, checked in SEAM_PROOFS]


AC_INPUT = "DropUnion.ACCanonicalPrefix"
AC_SHA = "74f05875d438cbc681a80f7fca6eafa759567f9873a4a4351ffd5df662097de6"
ORIGINAL_AC = "  unfold acProjectorCenter\n  exact (((continuous_apply (3:Fin 33)).continuousAt.comp ((continuous_apply (3:Fin 8)).continuousAt.comp (acCanonicalBasis_continuousAt s h))).neg).div_const 4".encode()
CHECKED_AC = "  have step : ∀ f : Mat33 → Fin 8 → E32, ContinuousAt f P →\n      ContinuousAt (fun Q : Mat33 => -(f Q 3 3) / 4) P := by\n    intro f hf\n    have row : ContinuousAt (fun Q : Mat33 => f Q 3) P :=\n      (continuous_apply (3 : Fin 8)).continuousAt.comp hf\n    have slot : ContinuousAt (fun Q : Mat33 => f Q 3 3) P :=\n      (continuous_apply (3 : Fin 33)).continuousAt.comp row\n    exact slot.neg.div_const 4\n  exact step (acCanonicalBasis s) (acCanonicalBasis_continuousAt s h)".encode()


# The original predicate, indices and each statement are preserved.
# The replacement proofs reuse identities for the initial coordinates
# and a general argument about the span of a family of eight vectors.
SUM_SOURCES = {
    "DropUnion.CActualBoundaryPath": ("Ch4Geom.M034", "a8f10ee80badaf1fb105e8e2dd2f3a458ff0fe21657ad8f506125f7505a93f65"),
    "DropUnion.AActualBoundaryPath": ("Ch4Geom.M037", "bc938cd9a12f8651d3107411b5cb3ad241db6d03822437d2425391fdaa297858"),
    "DropUnion.AHalfSpaceMembership": ("Ch4Geom.M030", "fa55bae88ddb2407f04e956e6cf91e1ee0a19e5e21b25d1d42735e656a3f168f"),
    "DropUnion.CHalfSpaceMembership": ("Ch4Geom.M032", "ca24fd6e96f8483877eeb1f8e215f3e3d7769e304434e4e1200eba471567584f"),
}
SUM_EDITS = {
    "DropUnion.CActualBoundaryPath": [
        ("cHalfProj_eq_actual_norm", "  let w := cHalfNorm u v k a b τ\n  let P := cHalfProj u v k a b τ\n  let G := cHalfG u v k a b τ\n  let F := normBasis25 .product24 w\n  have hG : ∀ i:Fin 8,i.val<6 → F i=G i := by\n    intro i hi\n    have hi6:i≠6 := by intro h; subst i; omega\n    have hi7:i≠7 := by intro h; subst i; omega\n    change polyToE32 (normPolyBasis25 .product24 w i)=cHalfG u v k a b τ i\n    simp only [cHalfG,hi6,hi7,ite_false]\n    rw [cHalfNorm_first6 u v k a b τ i hi]; rfl\n  have hlast : F 7=G 7 := by\n    change polyToE32 (normPolyBasis25 .product24 w 7)=cHalfG u v k a b τ 7\n    simp only [cHalfG,eq_self,ite_true]\n    rw [cHalfNorm_last u v k a b hτ]\n    -- the two distinct literal pivots\n    rfl\n  have hfifth : G 6=F 6+((Real.sqrt τ)⁻¹^2) • F 2 := by\n    change cHalfG u v k a b τ 6=_\n    simp only [cHalfG,eq_self,ite_true]\n    rw [cHalfP_mod_actual u v k a b hτ,map_add,←poly_smul,map_smul]\n    rfl\n  have hspan : Submodule.span ℝ (Set.range F)=Submodule.span ℝ (Set.range G) := by\n    apply le_antisymm\n    · apply Submodule.span_le.mpr\n      rintro _ ⟨i,rfl⟩\n      by_cases hi6:i=6\n      · subst i\n        have hF6 : F 6=G 6-((Real.sqrt τ)⁻¹^2) • G 2 := by\n          rw [hfifth,←hG 2 (by decide),add_sub_cancel_right]\n        rw [hF6]\n        exact Submodule.sub_mem _ (Submodule.subset_span ⟨6,rfl⟩)\n          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))\n      by_cases hi7:i=7\n      · subst i; rw [hlast]; exact Submodule.subset_span ⟨7,rfl⟩\n      · rw [hG i (by\n          have h:i.val≠6 := fun hh=>hi6 (Fin.ext hh)\n          have h':i.val≠7 := fun hh=>hi7 (Fin.ext hh)\n          omega)]\n        exact Submodule.subset_span ⟨i,rfl⟩\n    · apply Submodule.span_le.mpr\n      rintro _ ⟨i,rfl⟩\n      by_cases hi6:i=6\n      · subst i; rw [hfifth]\n        exact Submodule.add_mem _ (Submodule.subset_span ⟨6,rfl⟩)\n          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))\n      by_cases hi7:i=7\n      · subst i; rw [←hlast]; exact Submodule.subset_span ⟨7,rfl⟩\n      · rw [←hG i (by\n          have h:i.val≠6 := fun hh=>hi6 (Fin.ext hh)\n          have h':i.val≠7 := fun hh=>hi7 (Fin.ext hh)\n          omega)]\n        exact Submodule.subset_span ⟨i,rfl⟩\n  have hPfix : ∀ i,matVec33 P (F i)=F i := by\n    intro i; rw [←mem_subspaceOfProj_iff]\n    change F i∈subspaceOfProj (cHalfProj u v k a b τ)\n    rw [(cHalfProj_span u v k a b τ).2,←hspan]\n    exact Submodule.subset_span ⟨i,rfl⟩\n  have hP := (eq_projOfFrame_gramSchmidt8_of_fixes (cHalfProj_span u v k a b τ).1\n    (linearIndependent_normBasis25 .product24 w) hPfix).2\n  change P=normProj25 .product24 w at hP\n  exact hP".encode(),
         "  let w := cHalfNorm u v k a b τ\n  let P := cHalfProj u v k a b τ\n  let G := cHalfG u v k a b τ\n  let F := normBasis25 .product24 w\n  have hG : ∀ i:Fin 8,i.val<6 → F i=G i := by\n    intro i hi\n    have hi6:i≠6 := by intro h; subst i; omega\n    have hi7:i≠7 := by intro h; subst i; omega\n    change polyToE32 (normPolyBasis25 .product24 w i)=cHalfG u v k a b τ i\n    simp only [cHalfG,hi6,hi7,ite_false]\n    rw [cHalfNorm_first6 u v k a b τ i hi]; rfl\n  have hlast : F 7=G 7 := by\n    change polyToE32 (normPolyBasis25 .product24 w 7)=cHalfG u v k a b τ 7\n    simp only [cHalfG,eq_self,ite_true]\n    rw [cHalfNorm_last u v k a b hτ]\n    -- the two distinct literal pivots\n    rfl\n  have hfifth : G 6=F 6+((Real.sqrt τ)⁻¹^2) • F 2 := by\n    change cHalfG u v k a b τ 6=_\n    simp only [cHalfG,eq_self,ite_true]\n    rw [cHalfP_mod_actual u v k a b hτ,map_add,←poly_smul,map_smul]\n    have he : normPolyBasis25 .product24 w 2 = normS .product24 u :=\n      cHalfNorm_first6 u v k a b τ 2 (by decide)\n    rw [←he]\n    rfl\n  have project (P : Mat33) (F G : Fin 8 → E32) (z : ℝ)\n      (hP : P ∈ Gr8) (hsp : subspaceOfProj P = Submodule.span ℝ (Set.range G))\n      (hlin : LinearIndependent ℝ F) (hpre : ∀ i : Fin 8, i.val < 6 → F i = G i)\n      (hend : F 7 = G 7) (hstep : G 6 = F 6 + z • F 2) :\n      P = projOfFrame (gramSchmidt8 F) := by\n    have hfix : ∀ i : Fin 8, matVec33 P (F i) = F i := by\n      intro i\n      rw [←mem_subspaceOfProj_iff,hsp]\n      have inc (j : Fin 8) : G j ∈ Submodule.span ℝ (Set.range G) :=\n        Submodule.subset_span ⟨j,rfl⟩\n      by_cases h : i = 6\n      · subst i\n        rw [show F 6 = G 6 - z • G 2 by\n          rw [hstep,←hpre 2 (by decide),add_sub_cancel_right]]\n        exact Submodule.sub_mem _ (inc _) (Submodule.smul_mem _ _ (inc _))\n      by_cases h' : i = 7\n      · subst i\n        rw [hend]\n        exact inc _\n      have hb : i.val ≠ 7 := fun hi => h' (Fin.ext hi)\n      have ha : i.val ≠ 6 := fun hi => h (Fin.ext hi)\n      rw [hpre i (by omega)]\n      exact inc i\n    exact (eq_projOfFrame_gramSchmidt8_of_fixes hP hlin hfix).2\n  have hs := cHalfProj_span u v k a b τ\n  have hp : P = normProj25 .product24 w :=\n    project P F G ((Real.sqrt τ)⁻¹^2) hs.1 hs.2\n      (linearIndependent_normBasis25 .product24 w) hG hlast hfifth\n  exact hp".encode())
    ],
    "DropUnion.AActualBoundaryPath": [
        ("aHalfProj_eq_actual_norm", "  let w := aHalfNorm u v k τ\n  let P := aHalfProj u v k τ\n  let G := aHalfG u v k τ\n  let F := normBasis25 .square16 w\n  have hG : ∀ i:Fin 8,i.val<7 → F i=G i := by\n    intro i hi\n    have hne:i≠7 := by intro h;subst i;omega\n    change polyToE32 (normPolyBasis25 .square16 w i)=aHalfG u v k τ i\n    simp only [aHalfG,hne,ite_false]\n    rw [aHalfNorm_first7 u v k τ i hi]\n    rfl\n  have hlast : G 7=F 7+((Real.sqrt τ)⁻¹^2) • F 2 := by\n    change aHalfG u v k τ 7=_\n    simp only [aHalfG,eq_self,ite_true]\n    rw [aHalfY_mod_actual u v k hτ,map_add,←poly_smul,map_smul]\n    rfl\n  have hspan : Submodule.span ℝ (Set.range F)=Submodule.span ℝ (Set.range G) := by\n    apply le_antisymm\n    · apply Submodule.span_le.mpr\n      rintro _ ⟨i,rfl⟩\n      by_cases hi:i=7\n      · subst i\n        have hF7 : F 7=G 7-((Real.sqrt τ)⁻¹^2) • G 2 := by rw [hlast,←hG 2 (by decide),add_sub_cancel_right]\n        rw [hF7]\n        exact Submodule.sub_mem _ (Submodule.subset_span ⟨7,rfl⟩)\n          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))\n      · rw [hG i (by have h:i.val≠7 := fun hh=>hi (Fin.ext hh);omega)]\n        exact Submodule.subset_span ⟨i,rfl⟩\n    · apply Submodule.span_le.mpr\n      rintro _ ⟨i,rfl⟩\n      by_cases hi:i=7\n      · subst i; rw [hlast]\n        exact Submodule.add_mem _ (Submodule.subset_span ⟨7,rfl⟩)\n          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))\n      · rw [←hG i (by have h:i.val≠7 := fun hh=>hi (Fin.ext hh);omega)]\n        exact Submodule.subset_span ⟨i,rfl⟩\n  have hPfix : ∀ i,matVec33 P (F i)=F i := by\n    intro i\n    rw [←mem_subspaceOfProj_iff]\n    change F i∈subspaceOfProj (aHalfProj u v k τ)\n    rw [(aHalfProj_span u v k τ).2,←hspan]\n    exact Submodule.subset_span ⟨i,rfl⟩\n  have hP := (eq_projOfFrame_gramSchmidt8_of_fixes (aHalfProj_span u v k τ).1\n    (linearIndependent_normBasis25 .square16 w) hPfix).2\n  change P=normProj25 .square16 w at hP\n  exact hP".encode(),
         "  let w := aHalfNorm u v k τ\n  let P := aHalfProj u v k τ\n  let G := aHalfG u v k τ\n  let F := normBasis25 .square16 w\n  have hG : ∀ i:Fin 8,i.val<7 → F i=G i := by\n    intro i hi\n    have hne:i≠7 := by intro h;subst i;omega\n    change polyToE32 (normPolyBasis25 .square16 w i)=aHalfG u v k τ i\n    simp only [aHalfG,hne,ite_false]\n    rw [aHalfNorm_first7 u v k τ i hi]\n    rfl\n  have hlast : G 7=F 7+((Real.sqrt τ)⁻¹^2) • F 2 := by\n    change aHalfG u v k τ 7=_\n    simp only [aHalfG,eq_self,ite_true]\n    rw [aHalfY_mod_actual u v k hτ,map_add,←poly_smul,map_smul]\n    have he : normPolyBasis25 .square16 w 2 = normS .square16 u :=\n      aHalfNorm_first7 u v k τ 2 (by decide)\n    rw [←he]\n    rfl\n  have project (P : Mat33) (F G : Fin 8 → E32) (z : ℝ)\n      (hP : P ∈ Gr8) (hsp : subspaceOfProj P = Submodule.span ℝ (Set.range G))\n      (hlin : LinearIndependent ℝ F) (hpre : ∀ i : Fin 8, i.val < 7 → F i = G i)\n      (hstep : G 7 = F 7 + z • F 2) :\n      P = projOfFrame (gramSchmidt8 F) := by\n    have hfix : ∀ i : Fin 8, matVec33 P (F i) = F i := by\n      intro i\n      rw [←mem_subspaceOfProj_iff,hsp]\n      have inc (j : Fin 8) : G j ∈ Submodule.span ℝ (Set.range G) :=\n        Submodule.subset_span ⟨j,rfl⟩\n      by_cases h : i = 7\n      · subst i\n        rw [show F 7 = G 7 - z • G 2 by\n          rw [hstep,←hpre 2 (by decide),add_sub_cancel_right]]\n        exact Submodule.sub_mem _ (inc _) (Submodule.smul_mem _ _ (inc _))\n      have ha : i.val ≠ 7 := fun hi => h (Fin.ext hi)\n      rw [hpre i (by omega)]\n      exact inc i\n    exact (eq_projOfFrame_gramSchmidt8_of_fixes hP hlin hfix).2\n  have hs := aHalfProj_span u v k τ\n  have hp : P = normProj25 .square16 w :=\n    project P F G ((Real.sqrt τ)⁻¹^2) hs.1 hs.2\n      (linearIndependent_normBasis25 .square16 w) hG hlast\n  exact hp".encode())
    ],
    "DropUnion.AHalfSpaceMembership": [
        ("aHalfNorm_first7", "  fin_cases i <;> first | rfl | norm_num at hi".encode(),
         "  let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with\n    | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f\n  let front (u : Fin 25 → ℝ) (f : ℝ[X]) :=\n    let a : ℝ[X] := X * X\n    let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3\n    let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3\n    let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *\n      (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)\n    let E16 : ℝ[X] := (B + C (u 9) * X + C (u 10) * a) *\n      (D12 + C (u 11) * X + C (u 12) * a + C (u 13) * B + C (u 14) * C8)\n    rows a B C8 D12 E16 f\n  have initial (a b c d e f g : ℝ[X]) : rows a b c d e f i = rows a b c d e g i := by\n    fin_cases i <;> first | rfl | norm_num at hi\n  have rep (u : Fin 25 → ℝ) : ∃ f, normPolyBasis25 .square16 u = front u f := by\n    let a : ℝ[X] := X * X\n    let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3\n    let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3\n    let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *\n      (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)\n    let E16 : ℝ[X] := (B + C (u 9) * X + C (u 10) * a) *\n      (D12 + C (u 11) * X + C (u 12) * a + C (u 13) * B + C (u 14) * C8)\n    let F32 : ℝ[X] :=\n      (E16 + C (u 15) * X + C (u 16) * a + C (u 17) * B + C (u 18) * C8 + C (u 19) * D12) *\n      (E16 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)\n    exact ⟨F32,rfl⟩\n  have agree (x y : Fin 25 → ℝ) (f : ℝ[X])\n      (h0 : x 0=y 0) (h1 : x 1=y 1) (h2 : x 2=y 2)\n      (h3 : x 3=y 3) (h4 : x 4=y 4) (h5 : x 5=y 5)\n      (h6 : x 6=y 6) (h7 : x 7=y 7) (h8 : x 8=y 8)\n      (h9 : x 9=y 9) (h10 : x 10=y 10) (h11 : x 11=y 11)\n      (h12 : x 12=y 12) (h13 : x 13=y 13) (h14 : x 14=y 14) :\n      front x f = front y f := by\n    simp only [front,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]\n  let w := aHalfNorm u v k τ\n  obtain ⟨f,hw⟩ := rep w\n  obtain ⟨g,hu⟩ := rep u\n  have hx := agree w u f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl\n  have step : front u f i = front u g i := by\n    unfold front\n    exact initial _ _ _ _ _ _ g\n  exact (congrFun (hw.trans hx) i).trans (step.trans (congrFun hu i).symm)".encode()),
        ("aHalfNorm_last", "  let w := aHalfNorm u v k τ\n  change (normPolyBasis25 .square16 w 6+\n    C (w 15)*normX .square16 w+C (w 16)*normS .square16 w+C (w 17)*normQ .square16 w+\n      C (w 18)*normH .square16 w+C (w 19)*normT .square16 w)*\n    (normPolyBasis25 .square16 w 6+\n    C (w 20)*normX .square16 w+C (w 21)*normS .square16 w+C (w 22)*normQ .square16 w+\n      C (w 23)*normH .square16 w+C (w 24)*normT .square16 w)=_\n  have h6 : normPolyBasis25 .square16 w 6=normPolyBasis25 .square16 u 6 := rfl\n  have hX : normX .square16 w=normX .square16 u := rfl\n  have hS : normS .square16 w=normS .square16 u := rfl\n  have hQ : normQ .square16 w=normQ .square16 u := rfl\n  have hH : normH .square16 w=normH .square16 u := rfl\n  have hT : normT .square16 w=normT .square16 u := rfl\n  rw [h6,hX,hS,hQ,hH,hT]\n  change (normPolyBasis25 .square16 u 6+C (v 0+aNcoeff k τ 0)*normX .square16 u+\n    C (v 1+aNcoeff k τ 1)*normS .square16 u+C (v 2+aNcoeff k τ 2)*normQ .square16 u+\n    C (v 3+aNcoeff k τ 3)*normH .square16 u+C (v 4+aNcoeff k τ 4)*normT .square16 u)*\n    (normPolyBasis25 .square16 u 6+C (v 0-aNcoeff k τ 0)*normX .square16 u+\n    C (v 1-aNcoeff k τ 1)*normS .square16 u+C (v 2-aNcoeff k τ 2)*normQ .square16 u+\n    C (v 3-aNcoeff k τ 3)*normH .square16 u+C (v 4-aNcoeff k τ 4)*normT .square16 u)=_\n  unfold aLowShift\n  simp only [Pi.add_apply,Pi.sub_apply]; ring".encode(),
         "  have top (z : Fin 25 → ℝ) : normPolyBasis25 .square16 z 7 =\n    (normPolyBasis25 .square16 z 6+\n    C (z 15)*normX .square16 z+C (z 16)*normS .square16 z+C (z 17)*normQ .square16 z+\n      C (z 18)*normH .square16 z+C (z 19)*normT .square16 z)*\n    (normPolyBasis25 .square16 z 6+\n    C (z 20)*normX .square16 z+C (z 21)*normS .square16 z+C (z 22)*normQ .square16 z+\n      C (z 23)*normH .square16 z+C (z 24)*normT .square16 z) := by\n    let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with\n      | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f\n    let statement (r : Fin 8 → ℝ[X]) : Prop := r 7 =\n      (r 6+\n      C (z 15)*r 1+C (z 16)*r 2+C (z 17)*r 3+\n        C (z 18)*r 4+C (z 19)*r 5)*\n      (r 6+\n      C (z 20)*r 1+C (z 21)*r 2+C (z 22)*r 3+\n        C (z 23)*r 4+C (z 24)*r 5)\n    have law (a B C8 D12 E16 : ℝ[X]) :\n      let F32 : ℝ[X] :=\n        (E16 + C (z 15) * X + C (z 16) * a + C (z 17) * B + C (z 18) * C8 + C (z 19) * D12) *\n        (E16 + C (z 20) * X + C (z 21) * a + C (z 22) * B + C (z 23) * C8 + C (z 24) * D12)\n      statement (rows a B C8 D12 E16 F32) := by\n      rfl\n    let a : ℝ[X] := X * X\n    let B : ℝ[X] := X ^ 4 + C (z 0) * X ^ 3\n    let C8 : ℝ[X] := B * B + C (z 1) * (a * B) + C (z 2) * (X * B) + C (z 3) * X ^ 3\n    let D12 : ℝ[X] := (B + C (z 4) * X + C (z 5) * a) *\n      (C8 + C (z 6) * X + C (z 7) * a + C (z 8) * B)\n    let E16 : ℝ[X] := (B + C (z 9) * X + C (z 10) * a) *\n      (D12 + C (z 11) * X + C (z 12) * a + C (z 13) * B + C (z 14) * C8)\n    let F32 : ℝ[X] :=\n      (E16 + C (z 15) * X + C (z 16) * a + C (z 17) * B + C (z 18) * C8 + C (z 19) * D12) *\n      (E16 + C (z 20) * X + C (z 21) * a + C (z 22) * B + C (z 23) * C8 + C (z 24) * D12)\n    have iden : normPolyBasis25 .square16 z = rows a B C8 D12 E16 F32 := rfl\n    change statement (normPolyBasis25 .square16 z)\n    rw [iden]\n    exact law a B C8 D12 E16\n  let w := aHalfNorm u v k τ\n  change normPolyBasis25 .square16 w 7 = _\n  rw [top]\n  have h6 : normPolyBasis25 .square16 w 6=normPolyBasis25 .square16 u 6 :=\n    aHalfNorm_first7 u v k τ 6 (by decide)\n  have hX : normX .square16 w=normX .square16 u :=\n    aHalfNorm_first7 u v k τ 1 (by decide)\n  have hS : normS .square16 w=normS .square16 u :=\n    aHalfNorm_first7 u v k τ 2 (by decide)\n  have hQ : normQ .square16 w=normQ .square16 u :=\n    aHalfNorm_first7 u v k τ 3 (by decide)\n  have hH : normH .square16 w=normH .square16 u :=\n    aHalfNorm_first7 u v k τ 4 (by decide)\n  have hT : normT .square16 w=normT .square16 u :=\n    aHalfNorm_first7 u v k τ 5 (by decide)\n  rw [h6,hX,hS,hQ,hH,hT]\n  rw [show w 15=v 0+aNcoeff k τ 0 from rfl]\n  rw [show w 16=v 1+aNcoeff k τ 1 from rfl]\n  rw [show w 17=v 2+aNcoeff k τ 2 from rfl]\n  rw [show w 18=v 3+aNcoeff k τ 3 from rfl]\n  rw [show w 19=v 4+aNcoeff k τ 4 from rfl]\n  rw [show w 20=v 0-aNcoeff k τ 0 from rfl]\n  rw [show w 21=v 1-aNcoeff k τ 1 from rfl]\n  rw [show w 22=v 2-aNcoeff k τ 2 from rfl]\n  rw [show w 23=v 3-aNcoeff k τ 3 from rfl]\n  rw [show w 24=v 4-aNcoeff k τ 4 from rfl]\n  unfold aLowShift\n  simp only [Pi.add_apply,Pi.sub_apply,add_assoc]".encode()),
        ("aHalfProj_positive_actual", "  let w := aHalfNorm u v k τ\n  let P := aHalfProj u v k τ\n  let G := aHalfG u v k τ\n  let F := normBasis25 .square16 w\n  have hG : ∀ i:Fin 8,i.val<7 → F i=G i := by\n    intro i hi\n    have hne:i≠7 := by intro h;subst i;omega\n    change polyToE32 (normPolyBasis25 .square16 w i)=aHalfG u v k τ i\n    simp only [aHalfG,hne,ite_false]\n    rw [aHalfNorm_first7 u v k τ i hi]\n    rfl\n  have hlast : G 7=F 7+((Real.sqrt τ)⁻¹^2) • F 2 := by\n    change aHalfG u v k τ 7=_\n    simp only [aHalfG,eq_self,ite_true]\n    rw [aHalfY_mod_actual u v k hτ,map_add,←poly_smul,map_smul]\n    rfl\n  have hspan : Submodule.span ℝ (Set.range F)=Submodule.span ℝ (Set.range G) := by\n    apply le_antisymm\n    · apply Submodule.span_le.mpr\n      rintro _ ⟨i,rfl⟩\n      by_cases hi:i=7\n      · subst i\n        have hF7 : F 7=G 7-((Real.sqrt τ)⁻¹^2) • G 2 := by rw [hlast,←hG 2 (by decide),add_sub_cancel_right]\n        rw [hF7]\n        exact Submodule.sub_mem _ (Submodule.subset_span ⟨7,rfl⟩)\n          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))\n      · rw [hG i (by have h:i.val≠7 := fun hh=>hi (Fin.ext hh);omega)]\n        exact Submodule.subset_span ⟨i,rfl⟩\n    · apply Submodule.span_le.mpr\n      rintro _ ⟨i,rfl⟩\n      by_cases hi:i=7\n      · subst i; rw [hlast]\n        exact Submodule.add_mem _ (Submodule.subset_span ⟨7,rfl⟩)\n          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))\n      · rw [←hG i (by have h:i.val≠7 := fun hh=>hi (Fin.ext hh);omega)]\n        exact Submodule.subset_span ⟨i,rfl⟩\n  have hPfix : ∀ i,matVec33 P (F i)=F i := by\n    intro i\n    rw [←mem_subspaceOfProj_iff]\n    change F i∈subspaceOfProj (aHalfProj u v k τ)\n    rw [(aHalfProj_span u v k τ).2,←hspan]\n    exact Submodule.subset_span ⟨i,rfl⟩\n  have hP := (eq_projOfFrame_gramSchmidt8_of_fixes (aHalfProj_span u v k τ).1\n    (linearIndependent_normBasis25 .square16 w) hPfix).2\n  change P=normProj25 .square16 w at hP\n  change P∈ActualSpacesA\n  rw [hP]; exact aNormProj_actual w".encode(),
         "  let w := aHalfNorm u v k τ\n  let P := aHalfProj u v k τ\n  let G := aHalfG u v k τ\n  let F := normBasis25 .square16 w\n  have hG : ∀ i:Fin 8,i.val<7 → F i=G i := by\n    intro i hi\n    have hne:i≠7 := by intro h;subst i;omega\n    change polyToE32 (normPolyBasis25 .square16 w i)=aHalfG u v k τ i\n    simp only [aHalfG,hne,ite_false]\n    rw [aHalfNorm_first7 u v k τ i hi]\n    rfl\n  have hlast : G 7=F 7+((Real.sqrt τ)⁻¹^2) • F 2 := by\n    change aHalfG u v k τ 7=_\n    simp only [aHalfG,eq_self,ite_true]\n    rw [aHalfY_mod_actual u v k hτ,map_add,←poly_smul,map_smul]\n    have he : normPolyBasis25 .square16 w 2 = normS .square16 u :=\n      aHalfNorm_first7 u v k τ 2 (by decide)\n    rw [←he]\n    rfl\n  have project (P : Mat33) (F G : Fin 8 → E32) (z : ℝ)\n      (hP : P ∈ Gr8) (hsp : subspaceOfProj P = Submodule.span ℝ (Set.range G))\n      (hlin : LinearIndependent ℝ F) (hpre : ∀ i : Fin 8, i.val < 7 → F i = G i)\n      (hstep : G 7 = F 7 + z • F 2) :\n      P = projOfFrame (gramSchmidt8 F) := by\n    have hfix : ∀ i : Fin 8, matVec33 P (F i) = F i := by\n      intro i\n      rw [←mem_subspaceOfProj_iff,hsp]\n      have inc (j : Fin 8) : G j ∈ Submodule.span ℝ (Set.range G) :=\n        Submodule.subset_span ⟨j,rfl⟩\n      by_cases h : i = 7\n      · subst i\n        rw [show F 7 = G 7 - z • G 2 by\n          rw [hstep,←hpre 2 (by decide),add_sub_cancel_right]]\n        exact Submodule.sub_mem _ (inc _) (Submodule.smul_mem _ _ (inc _))\n      have ha : i.val ≠ 7 := fun hi => h (Fin.ext hi)\n      rw [hpre i (by omega)]\n      exact inc i\n    exact (eq_projOfFrame_gramSchmidt8_of_fixes hP hlin hfix).2\n  have hs := aHalfProj_span u v k τ\n  have hp : P = normProj25 .square16 w :=\n    project P F G ((Real.sqrt τ)⁻¹^2) hs.1 hs.2\n      (linearIndependent_normBasis25 .square16 w) hG hlast\n  exact Eq.mpr (congrArg (fun Q => Q ∈ ActualSpacesA) hp) (aNormProj_actual w)".encode())
    ],
    "DropUnion.CHalfSpaceMembership": [
        ("cHalfNorm_first6", "  fin_cases i <;> first | rfl | norm_num at hi".encode(),
         "  let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with\n    | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f\n  let front (u : Fin 25 → ℝ) (e f : ℝ[X]) :=\n    let a : ℝ[X] := X * X\n    let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3\n    let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3\n    let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *\n      (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)\n    rows a B C8 D12 e f\n  have initial (a b c d e f g h : ℝ[X]) : rows a b c d e f i = rows a b c d g h i := by\n    fin_cases i <;> first | rfl | norm_num at hi\n  have rep (u : Fin 25 → ℝ) : ∃ e f, normPolyBasis25 .product24 u = front u e f := by\n    let a : ℝ[X] := X * X\n    let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3\n    let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3\n    let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *\n      (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)\n    let E24 : ℝ[X] := (D12 + C (u 9) * X + C (u 10) * a + C (u 11) * B + C (u 12) * C8) *\n      (D12 + C (u 13) * X + C (u 14) * a + C (u 15) * B + C (u 16) * C8)\n    let F32 : ℝ[X] := (C8 + C (u 17) * X + C (u 18) * a + C (u 19) * B) *\n      (E24 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)\n    exact ⟨E24,F32,rfl⟩\n  have agree (x y : Fin 25 → ℝ) (e f : ℝ[X])\n      (h0 : x 0=y 0) (h1 : x 1=y 1) (h2 : x 2=y 2)\n      (h3 : x 3=y 3) (h4 : x 4=y 4) (h5 : x 5=y 5)\n      (h6 : x 6=y 6) (h7 : x 7=y 7) (h8 : x 8=y 8) :\n      front x e f = front y e f := by\n    simp only [front,h0,h1,h2,h3,h4,h5,h6,h7,h8]\n  let w := cHalfNorm u v k a b τ\n  obtain ⟨e,f,hw⟩ := rep w\n  obtain ⟨g,h,hu⟩ := rep u\n  have hx := agree w u e f rfl rfl rfl rfl rfl rfl rfl rfl rfl\n  have step : front u e f i = front u g h i := by\n    unfold front\n    exact initial _ _ _ _ _ _ g h\n  exact (congrFun (hw.trans hx) i).trans (step.trans (congrFun hu i).symm)".encode()),
        ("cHalfNorm_fifth", "  let w := cHalfNorm u v k a b τ\n  -- Use actual first-six equality, not large polynomial normalization.\n  change (normT .product24 w+C (w 9)*normX .product24 w+C (w 10)*normS .product24 w+\n      C (w 11)*normQ .product24 w+C (w 12)*normH .product24 w)*\n    (normT .product24 w+C (w 13)*normX .product24 w+C (w 14)*normS .product24 w+\n      C (w 15)*normQ .product24 w+C (w 16)*normH .product24 w)=_\n  have hX : normX .product24 w=normX .product24 u := cHalfNorm_first6 u v k a b τ 1 (by decide)\n  have hS : normS .product24 w=normS .product24 u := cHalfNorm_first6 u v k a b τ 2 (by decide)\n  have hQ : normQ .product24 w=normQ .product24 u := cHalfNorm_first6 u v k a b τ 3 (by decide)\n  have hH : normH .product24 w=normH .product24 u := cHalfNorm_first6 u v k a b τ 4 (by decide)\n  have hT : normT .product24 w=normT .product24 u := cHalfNorm_first6 u v k a b τ 5 (by decide)\n  rw [hX,hS,hQ,hH,hT]\n  change (normT .product24 u+C (v 0+cNcoeff k τ 0)*normX .product24 u+\n      C (v 1+cNcoeff k τ 1)*normS .product24 u+C (v 2+cNcoeff k τ 2)*normQ .product24 u+\n      C (v 3+cNcoeff k τ 3)*normH .product24 u)*\n    (normT .product24 u+C (v 0-cNcoeff k τ 0)*normX .product24 u+\n      C (v 1-cNcoeff k τ 1)*normS .product24 u+C (v 2-cNcoeff k τ 2)*normQ .product24 u+\n      C (v 3-cNcoeff k τ 3)*normH .product24 u)=_\n  unfold cLow8 normLower3\n  simp only [Pi.add_apply,Pi.sub_apply]; ring".encode(),
         "  have top (z : Fin 25 → ℝ) : normPolyBasis25 .product24 z 6 =\n    (normT .product24 z+C (z 9)*normX .product24 z+C (z 10)*normS .product24 z+\n      C (z 11)*normQ .product24 z+C (z 12)*normH .product24 z)*\n    (normT .product24 z+C (z 13)*normX .product24 z+C (z 14)*normS .product24 z+\n      C (z 15)*normQ .product24 z+C (z 16)*normH .product24 z) := by\n    let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with\n      | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f\n    let statement (r : Fin 8 → ℝ[X]) : Prop := r 6 =\n      (r 5+C (z 9)*r 1+C (z 10)*r 2+\n        C (z 11)*r 3+C (z 12)*r 4)*\n      (r 5+C (z 13)*r 1+C (z 14)*r 2+\n        C (z 15)*r 3+C (z 16)*r 4)\n    have law (a B C8 D12 F32 : ℝ[X]) :\n      let E24 : ℝ[X] := (D12 + C (z 9) * X + C (z 10) * a + C (z 11) * B + C (z 12) * C8) *\n        (D12 + C (z 13) * X + C (z 14) * a + C (z 15) * B + C (z 16) * C8)\n\n      statement (rows a B C8 D12 E24 F32) := by\n      rfl\n    let a : ℝ[X] := X * X\n    let B : ℝ[X] := X ^ 4 + C (z 0) * X ^ 3\n    let C8 : ℝ[X] := B * B + C (z 1) * (a * B) + C (z 2) * (X * B) + C (z 3) * X ^ 3\n    let D12 : ℝ[X] := (B + C (z 4) * X + C (z 5) * a) *\n      (C8 + C (z 6) * X + C (z 7) * a + C (z 8) * B)\n    let E24 : ℝ[X] := (D12 + C (z 9) * X + C (z 10) * a + C (z 11) * B + C (z 12) * C8) *\n      (D12 + C (z 13) * X + C (z 14) * a + C (z 15) * B + C (z 16) * C8)\n    let F32 : ℝ[X] := (C8 + C (z 17) * X + C (z 18) * a + C (z 19) * B) *\n      (E24 + C (z 20) * X + C (z 21) * a + C (z 22) * B + C (z 23) * C8 + C (z 24) * D12)\n    have iden : normPolyBasis25 .product24 z = rows a B C8 D12 E24 F32 := rfl\n    change statement (normPolyBasis25 .product24 z)\n    rw [iden]\n    exact law a B C8 D12 F32\n  let w := cHalfNorm u v k a b τ\n  change normPolyBasis25 .product24 w 6 = _\n  rw [top]\n  have hX : normX .product24 w=normX .product24 u := cHalfNorm_first6 u v k a b τ 1 (by decide)\n  have hS : normS .product24 w=normS .product24 u := cHalfNorm_first6 u v k a b τ 2 (by decide)\n  have hQ : normQ .product24 w=normQ .product24 u := cHalfNorm_first6 u v k a b τ 3 (by decide)\n  have hH : normH .product24 w=normH .product24 u := cHalfNorm_first6 u v k a b τ 4 (by decide)\n  have hT : normT .product24 w=normT .product24 u := cHalfNorm_first6 u v k a b τ 5 (by decide)\n  rw [hX,hS,hQ,hH,hT]\n  rw [show w 9=v 0+cNcoeff k τ 0 from rfl]\n  rw [show w 10=v 1+cNcoeff k τ 1 from rfl]\n  rw [show w 11=v 2+cNcoeff k τ 2 from rfl]\n  rw [show w 12=v 3+cNcoeff k τ 3 from rfl]\n  rw [show w 13=v 0-cNcoeff k τ 0 from rfl]\n  rw [show w 14=v 1-cNcoeff k τ 1 from rfl]\n  rw [show w 15=v 2-cNcoeff k τ 2 from rfl]\n  rw [show w 16=v 3-cNcoeff k τ 3 from rfl]\n  unfold cLow8 normLower3\n  simp only [Pi.add_apply,Pi.sub_apply,add_assoc]".encode()),
        ("cHalfNorm_last", "  let w := cHalfNorm u v k a b τ\n  change (normH .product24 w+C (w 17)*normX .product24 w+C (w 18)*normS .product24 w+\n      C (w 19)*normQ .product24 w)*\n    (normPolyBasis25 .product24 w 6+C (w 20)*normX .product24 w+C (w 21)*normS .product24 w+\n      C (w 22)*normQ .product24 w+C (w 23)*normH .product24 w+C (w 24)*normT .product24 w)=_\n  have hX : normX .product24 w=normX .product24 u := cHalfNorm_first6 u v k a b τ 1 (by decide)\n  have hS : normS .product24 w=normS .product24 u := cHalfNorm_first6 u v k a b τ 2 (by decide)\n  have hQ : normQ .product24 w=normQ .product24 u := cHalfNorm_first6 u v k a b τ 3 (by decide)\n  have hH : normH .product24 w=normH .product24 u := cHalfNorm_first6 u v k a b τ 4 (by decide)\n  have hT : normT .product24 w=normT .product24 u := cHalfNorm_first6 u v k a b τ 5 (by decide)\n  rw [hX,hS,hQ,hH,hT]\n  change (normH .product24 u+C (b 0)*normX .product24 u+C (b 1)*normS .product24 u+C (b 2)*normQ .product24 u)*\n    (normPolyBasis25 .product24 w 6+C (a 0)*normX .product24 u+\n      C (a 1+(Real.sqrt τ)⁻¹^2)*normS .product24 u+C (a 2)*normQ .product24 u+\n      C (a 3)*normH .product24 u+C (a 4)*normT .product24 u)=_\n  have hp : normPolyBasis25 .product24 w 6=cHalfP u v k τ-C ((Real.sqrt τ)⁻¹^2)*normS .product24 u :=\n    eq_sub_of_add_eq (cHalfP_mod_actual u v k a b hτ).symm\n  rw [hp]\n  unfold cHalfZ cLow12 normLower3\n  simp only [map_add]; ring".encode(),
         "  have top (z : Fin 25 → ℝ) : normPolyBasis25 .product24 z 7 =\n    (normH .product24 z+C (z 17)*normX .product24 z+C (z 18)*normS .product24 z+\n      C (z 19)*normQ .product24 z)*\n    (normPolyBasis25 .product24 z 6+C (z 20)*normX .product24 z+C (z 21)*normS .product24 z+\n      C (z 22)*normQ .product24 z+C (z 23)*normH .product24 z+C (z 24)*normT .product24 z) := by\n    let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with\n      | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f\n    let statement (r : Fin 8 → ℝ[X]) : Prop := r 7 =\n      (r 4+C (z 17)*r 1+C (z 18)*r 2+\n        C (z 19)*r 3)*\n      (r 6+C (z 20)*r 1+C (z 21)*r 2+\n        C (z 22)*r 3+C (z 23)*r 4+C (z 24)*r 5)\n    have law (a B C8 D12 E24 : ℝ[X]) :\n      let F32 : ℝ[X] := (C8 + C (z 17) * X + C (z 18) * a + C (z 19) * B) *\n        (E24 + C (z 20) * X + C (z 21) * a + C (z 22) * B + C (z 23) * C8 + C (z 24) * D12)\n      statement (rows a B C8 D12 E24 F32) := by\n      rfl\n    let a : ℝ[X] := X * X\n    let B : ℝ[X] := X ^ 4 + C (z 0) * X ^ 3\n    let C8 : ℝ[X] := B * B + C (z 1) * (a * B) + C (z 2) * (X * B) + C (z 3) * X ^ 3\n    let D12 : ℝ[X] := (B + C (z 4) * X + C (z 5) * a) *\n      (C8 + C (z 6) * X + C (z 7) * a + C (z 8) * B)\n    let E24 : ℝ[X] := (D12 + C (z 9) * X + C (z 10) * a + C (z 11) * B + C (z 12) * C8) *\n      (D12 + C (z 13) * X + C (z 14) * a + C (z 15) * B + C (z 16) * C8)\n    let F32 : ℝ[X] := (C8 + C (z 17) * X + C (z 18) * a + C (z 19) * B) *\n      (E24 + C (z 20) * X + C (z 21) * a + C (z 22) * B + C (z 23) * C8 + C (z 24) * D12)\n    have iden : normPolyBasis25 .product24 z = rows a B C8 D12 E24 F32 := rfl\n    change statement (normPolyBasis25 .product24 z)\n    rw [iden]\n    exact law a B C8 D12 E24\n  let w := cHalfNorm u v k a b τ\n  change normPolyBasis25 .product24 w 7 = _\n  rw [top]\n  have hX : normX .product24 w=normX .product24 u := cHalfNorm_first6 u v k a b τ 1 (by decide)\n  have hS : normS .product24 w=normS .product24 u := cHalfNorm_first6 u v k a b τ 2 (by decide)\n  have hQ : normQ .product24 w=normQ .product24 u := cHalfNorm_first6 u v k a b τ 3 (by decide)\n  have hH : normH .product24 w=normH .product24 u := cHalfNorm_first6 u v k a b τ 4 (by decide)\n  have hT : normT .product24 w=normT .product24 u := cHalfNorm_first6 u v k a b τ 5 (by decide)\n  rw [hX,hS,hQ,hH,hT]\n  rw [show w 17=b 0 from rfl]\n  rw [show w 18=b 1 from rfl]\n  rw [show w 19=b 2 from rfl]\n  rw [show w 20=a 0 from rfl]\n  rw [show w 21=a 1+(Real.sqrt τ)⁻¹^2 from rfl]\n  rw [show w 22=a 2 from rfl]\n  rw [show w 23=a 3 from rfl]\n  rw [show w 24=a 4 from rfl]\n  have hp : normPolyBasis25 .product24 w 6=cHalfP u v k τ-C ((Real.sqrt τ)⁻¹^2)*normS .product24 u :=\n    eq_sub_of_add_eq (cHalfP_mod_actual u v k a b hτ).symm\n  rw [hp]\n  unfold cHalfZ cLow12 normLower3\n  simp only [map_add]; ring".encode()),
        ("cHalfProj_positive_actual", "  let w := cHalfNorm u v k a b τ\n  let P := cHalfProj u v k a b τ\n  let G := cHalfG u v k a b τ\n  let F := normBasis25 .product24 w\n  have hG : ∀ i:Fin 8,i.val<6 → F i=G i := by\n    intro i hi\n    have hi6:i≠6 := by intro h; subst i; omega\n    have hi7:i≠7 := by intro h; subst i; omega\n    change polyToE32 (normPolyBasis25 .product24 w i)=cHalfG u v k a b τ i\n    simp only [cHalfG,hi6,hi7,ite_false]\n    rw [cHalfNorm_first6 u v k a b τ i hi]; rfl\n  have hlast : F 7=G 7 := by\n    change polyToE32 (normPolyBasis25 .product24 w 7)=cHalfG u v k a b τ 7\n    simp only [cHalfG,eq_self,ite_true]\n    rw [cHalfNorm_last u v k a b hτ]\n    -- the two distinct literal pivots\n    rfl\n  have hfifth : G 6=F 6+((Real.sqrt τ)⁻¹^2) • F 2 := by\n    change cHalfG u v k a b τ 6=_\n    simp only [cHalfG,eq_self,ite_true]\n    rw [cHalfP_mod_actual u v k a b hτ,map_add,←poly_smul,map_smul]\n    rfl\n  have hspan : Submodule.span ℝ (Set.range F)=Submodule.span ℝ (Set.range G) := by\n    apply le_antisymm\n    · apply Submodule.span_le.mpr\n      rintro _ ⟨i,rfl⟩\n      by_cases hi6:i=6\n      · subst i\n        have hF6 : F 6=G 6-((Real.sqrt τ)⁻¹^2) • G 2 := by\n          rw [hfifth,←hG 2 (by decide),add_sub_cancel_right]\n        rw [hF6]\n        exact Submodule.sub_mem _ (Submodule.subset_span ⟨6,rfl⟩)\n          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))\n      by_cases hi7:i=7\n      · subst i; rw [hlast]; exact Submodule.subset_span ⟨7,rfl⟩\n      · rw [hG i (by\n          have h:i.val≠6 := fun hh=>hi6 (Fin.ext hh)\n          have h':i.val≠7 := fun hh=>hi7 (Fin.ext hh)\n          omega)]\n        exact Submodule.subset_span ⟨i,rfl⟩\n    · apply Submodule.span_le.mpr\n      rintro _ ⟨i,rfl⟩\n      by_cases hi6:i=6\n      · subst i; rw [hfifth]\n        exact Submodule.add_mem _ (Submodule.subset_span ⟨6,rfl⟩)\n          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))\n      by_cases hi7:i=7\n      · subst i; rw [←hlast]; exact Submodule.subset_span ⟨7,rfl⟩\n      · rw [←hG i (by\n          have h:i.val≠6 := fun hh=>hi6 (Fin.ext hh)\n          have h':i.val≠7 := fun hh=>hi7 (Fin.ext hh)\n          omega)]\n        exact Submodule.subset_span ⟨i,rfl⟩\n  have hPfix : ∀ i,matVec33 P (F i)=F i := by\n    intro i; rw [←mem_subspaceOfProj_iff]\n    change F i∈subspaceOfProj (cHalfProj u v k a b τ)\n    rw [(cHalfProj_span u v k a b τ).2,←hspan]\n    exact Submodule.subset_span ⟨i,rfl⟩\n  have hP := (eq_projOfFrame_gramSchmidt8_of_fixes (cHalfProj_span u v k a b τ).1\n    (linearIndependent_normBasis25 .product24 w) hPfix).2\n  change P=normProj25 .product24 w at hP\n  change P∈ActualSpacesC\n  rw [hP]; exact cNormProj_actual w".encode(),
         "  let w := cHalfNorm u v k a b τ\n  let P := cHalfProj u v k a b τ\n  let G := cHalfG u v k a b τ\n  let F := normBasis25 .product24 w\n  have hG : ∀ i:Fin 8,i.val<6 → F i=G i := by\n    intro i hi\n    have hi6:i≠6 := by intro h; subst i; omega\n    have hi7:i≠7 := by intro h; subst i; omega\n    change polyToE32 (normPolyBasis25 .product24 w i)=cHalfG u v k a b τ i\n    simp only [cHalfG,hi6,hi7,ite_false]\n    rw [cHalfNorm_first6 u v k a b τ i hi]; rfl\n  have hlast : F 7=G 7 := by\n    change polyToE32 (normPolyBasis25 .product24 w 7)=cHalfG u v k a b τ 7\n    simp only [cHalfG,eq_self,ite_true]\n    rw [cHalfNorm_last u v k a b hτ]\n    -- the two distinct literal pivots\n    rfl\n  have hfifth : G 6=F 6+((Real.sqrt τ)⁻¹^2) • F 2 := by\n    change cHalfG u v k a b τ 6=_\n    simp only [cHalfG,eq_self,ite_true]\n    rw [cHalfP_mod_actual u v k a b hτ,map_add,←poly_smul,map_smul]\n    have he : normPolyBasis25 .product24 w 2 = normS .product24 u :=\n      cHalfNorm_first6 u v k a b τ 2 (by decide)\n    rw [←he]\n    rfl\n  have project (P : Mat33) (F G : Fin 8 → E32) (z : ℝ)\n      (hP : P ∈ Gr8) (hsp : subspaceOfProj P = Submodule.span ℝ (Set.range G))\n      (hlin : LinearIndependent ℝ F) (hpre : ∀ i : Fin 8, i.val < 6 → F i = G i)\n      (hend : F 7 = G 7) (hstep : G 6 = F 6 + z • F 2) :\n      P = projOfFrame (gramSchmidt8 F) := by\n    have hfix : ∀ i : Fin 8, matVec33 P (F i) = F i := by\n      intro i\n      rw [←mem_subspaceOfProj_iff,hsp]\n      have inc (j : Fin 8) : G j ∈ Submodule.span ℝ (Set.range G) :=\n        Submodule.subset_span ⟨j,rfl⟩\n      by_cases h : i = 6\n      · subst i\n        rw [show F 6 = G 6 - z • G 2 by\n          rw [hstep,←hpre 2 (by decide),add_sub_cancel_right]]\n        exact Submodule.sub_mem _ (inc _) (Submodule.smul_mem _ _ (inc _))\n      by_cases h' : i = 7\n      · subst i\n        rw [hend]\n        exact inc _\n      have hb : i.val ≠ 7 := fun hi => h' (Fin.ext hi)\n      have ha : i.val ≠ 6 := fun hi => h (Fin.ext hi)\n      rw [hpre i (by omega)]\n      exact inc i\n    exact (eq_projOfFrame_gramSchmidt8_of_fixes hP hlin hfix).2\n  have hs := cHalfProj_span u v k a b τ\n  have hp : P = normProj25 .product24 w :=\n    project P F G ((Real.sqrt τ)⁻¹^2) hs.1 hs.2\n      (linearIndependent_normBasis25 .product24 w) hG hlast hfifth\n  exact Eq.mpr (congrArg (fun Q => Q ∈ ActualSpacesC) hp) (cNormProj_actual w)".encode())
    ]
}


SUM_SOURCES["DropUnion.BCenteredActualDensity"] = ("Ch4Geom.M028", "b9ba1ef131758d27c324319fe21a33a565002010de2958845387eac790fb62e1")
SUM_EDITS["DropUnion.BCenteredActualDensity"] = [
    ("centered_actual_B_dense", """  obtain ⟨Q,hQ,hlim⟩ := mem_closure_iff_seq_limit.mp hP.1
  have hOrd (n:ℕ) : Q n∈BOrdinary := by
    obtain ⟨u,hu⟩ := actualSpaces_subset_range_normProj25 .product20 (hQ n)
    rw [←hu]
    exact ⟨subset_closure (bNormProj_actual u),actual_norm_pivot_det .product20 u⟩
  let q : ℕ→BOrdinary := fun n=>⟨Q n,hOrd n⟩
  let p : BOrdinary := ⟨P,hP⟩
  have hq : Tendsto q atTop (𝓝 p) := tendsto_subtype_rng.mpr hlim
  let z : ℕ→BOrdinary := fun n=>BOrdinaryShift (BCenterCoord (q n)) (q n)
  have hz : Tendsto z atTop (𝓝 p) := by
    have hp : BOrdinaryShift (BCenterCoord p) p=p := by
      apply Subtype.ext
      change affineSpaceProj (bProjectorCenter P) P=P
      rw [hc,affineSpaceProj_zero_Gr8 (OmegaB_subset_Gr8 hP.1)]
    have h := continuous_BOrdinaryShift.continuousAt.tendsto.comp ((continuous_BCenterCoord.continuousAt.tendsto.comp hq).prodMk_nhds hq)
    change Tendsto z atTop (𝓝 (BOrdinaryShift (BCenterCoord p) p)) at h
    rwa [hp] at h
  have hza (n:ℕ) : (z n).val∈ActualSpacesB := affineSpaceProj_actual_B _ (hQ n)
  choose u hu using fun n=>actualSpaces_subset_range_normProj25 .product20 (hza n)
  refine ⟨u,?_,?_⟩
  · intro n
    have hcn : BCenterCoord (z n)=0 := by
      change BCenterCoord (BOrdinaryShift (BCenterCoord (q n)) (q n))=0
      rw [BCenterCoord_shift,sub_self]
    change bProjectorCenter (z n).val=0 at hcn
    rw [←hu n,bProjectorCenter_actual] at hcn
    unfold bCenter at hcn
    linarith
  · have hv := continuous_subtypeVal.continuousAt.tendsto.comp hz
    change Tendsto (fun n=>(z n).val) atTop (𝓝 P) at hv
    exact hv.congr' (Eventually.of_forall fun n=>(hu n).symm)""".encode(), """  let recenter (q : BOrdinary) := (BCenterSplit q).2.val
  have cont : Continuous recenter := by
    have s := continuous_snd.comp continuous_BCenterSplit
    exact continuous_subtypeVal.comp s
  have chosen (q : BOrdinary) (ha : q.val∈ActualSpacesB) :
      ∃ u : Fin 25→ℝ, u 0=0 ∧ normProj25 .product20 u=(recenter q).val := by
    have a : (recenter q).val∈ActualSpacesB := affineSpaceProj_actual_B (BCenterCoord q) ha
    obtain ⟨u,hu⟩ := actualSpaces_subset_range_normProj25 .product20 a
    refine ⟨u,?_,hu⟩
    have z : BCenterCoord (recenter q)=0 := (BCenterSplit q).2.property
    have y : bCenter u=0 := by
      rw [←bProjectorCenter_actual,hu]
      exact z
    change -u 0 / 4=0 at y
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp y).resolve_right (by norm_num))
  let p : BOrdinary := ⟨P,hP⟩
  have fixed : (recenter p).val=P := by
    change affineSpaceProj (bProjectorCenter P) P=P
    rw [hc,affineSpaceProj_zero_Gr8 (OmegaB_subset_Gr8 hP.1)]
  have lift (R : Mat33) (a : R∈ActualSpacesB) : R∈BOrdinary := by
    obtain ⟨u,hu⟩ := actualSpaces_subset_range_normProj25 .product20 a
    rw [←hu]
    exact ⟨subset_closure (bNormProj_actual u),actual_norm_pivot_det .product20 u⟩
  obtain ⟨Q,hQ,hlim⟩ := mem_closure_iff_seq_limit.mp hP.1
  let q : ℕ→BOrdinary := fun n=>⟨Q n,lift _ (hQ n)⟩
  have hq : Tendsto q atTop (𝓝 p) := tendsto_subtype_rng.mpr hlim
  have hz : Tendsto (fun n=>(recenter (q n)).val) atTop (𝓝 (recenter p).val) :=
    tendsto_subtype_rng.mp ((cont.tendsto p).comp hq)
  rw [fixed] at hz
  choose u hzero hu using fun n=>chosen (q n) (hQ n)
  exact ⟨u,hzero,hz.congr' (Eventually.of_forall fun n=>(hu n).symm)⟩""".encode()),
]


SUM_SOURCES["DropUnion.AActualHalfDifference"] = ("Ch4Geom.M048", "68a412b740101e343013041b3993cc2c3eef22931e94a78060ba9493f023017a")
SUM_EDITS["DropUnion.AActualHalfDifference"] = [
    ("aHalfK_centered_shift", """  unfold aLowShift aEdgeK
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  change (C 0*normX .square16 u+C 0*normS .square16 u+C 0*normQ .square16 u+
    C (u 14+1)*nb u 4+C 1*nb u 5).comp (X+C (bCenter u)) = _
  simp only [map_zero,map_one,zero_mul,add_zero,zero_add,one_mul,add_comp,mul_comp,C_comp]
  rw [bCenter_octic,bCenter_dodecic]
  unfold aHalfKCentered aN eplusPoly
  simp only [map_add,map_mul,map_one]
  ring""".encode(), """  have sum (H T : ℝ[X]) (j h4 h2 h1 h0 t8 t4 t2 t1 t0 : ℝ) :
      C (j+1)*(H+C h4*Q_poly+C h2*S_poly+C h1*X+C h0)+
        (T+C t8*H+C t4*Q_poly+C t2*S_poly+C t1*X+C t0) =
      C 1*T+C (t8+j+1)*H+
        (C (t4+(j+1)*h4)*Q_poly+C (t2+(j+1)*h2)*S_poly+C (t1+(j+1)*h1)*X)+
        C (t0+(j+1)*h0) := by
    simp only [map_add,map_mul,map_one]
    ring
  have h : normH .square16 u=nb u 4 := bNorm_common_poly .square16 u 4 (by decide)
  have t : normT .square16 u=nb u 5 := bNorm_common_poly .square16 u 5 (by decide)
  unfold aLowShift aEdgeK
  change (C 0*normX .square16 u+C 0*normS .square16 u+C 0*normQ .square16 u+
    C (u 14+1)*normH .square16 u+C 1*normT .square16 u).comp (X+C (bCenter u)) = _
  simp only [map_zero,map_one,zero_mul,add_zero,zero_add,one_mul,add_comp,mul_comp,C_comp]
  rw [h,t,bCenter_octic,bCenter_dodecic]
  unfold aHalfKCentered aN eplusPoly
  exact sum (H_drop (bCenteredPrefix u)) (T_drop (bCenteredPrefix u)) (u 14)
    (bCenteredH4 u) (bCenteredH2 u) (bCenteredH1 u) (bCenteredH0 u)
    (bCenterT8 u) (bCenterT4 u) (bCenterT2 u) (bCenterT1 u) (bCenterT0 u)""".encode()),
    ("aHalf_difference", """  let w:=aHalfNorm u v (aEdgeK u) τ
  let L:=(aLowShift w (fun i=>v i+aNcoeff (aEdgeK u) τ i)).comp (X+C (bCenter u))
  let R:=(aLowShift w (fun i=>v i-aNcoeff (aEdgeK u) τ i)).comp (X+C (bCenter u))
  let A:=(normPolyBasis25 .square16 w 6).comp (X+C (bCenter u))-
    M_A_poly (bCenteredPrefix w) (aShiftA w) (aShiftB w) (aShiftOmega w) (aShiftP w)
  have hvl : (![w 15,w 16,w 17,w 18,w 19]:Fin 5→ℝ)=(fun i=>v i+aNcoeff (aEdgeK u) τ i):=by
    funext i;fin_cases i <;> rfl
  have hvr : (![w 20,w 21,w 22,w 23,w 24]:Fin 5→ℝ)=(fun i=>v i-aNcoeff (aEdgeK u) τ i):=by
    funext i;fin_cases i <;> rfl
  change aActualDifference w=_
  unfold aActualDifference
  dsimp only
  rw [hvl,hvr]
  have hL : (normPolyBasis25 .square16 w 6).comp (X+C (bCenter w))+
    (aLowShift w (fun i=>v i+aNcoeff (aEdgeK u) τ i)).comp (X+C (bCenter w))-
      M_A_poly (bCenteredPrefix w) (aShiftA w) (aShiftB w) (aShiftOmega w) (aShiftP w)=A+L := by
    unfold A L; have hc:bCenter w=bCenter u:=rfl;rw [hc];ring
  have hR : (normPolyBasis25 .square16 w 6).comp (X+C (bCenter w))+
    (aLowShift w (fun i=>v i-aNcoeff (aEdgeK u) τ i)).comp (X+C (bCenter w))-
      M_A_poly (bCenteredPrefix w) (aShiftA w) (aShiftB w) (aShiftOmega w) (aShiftP w)=A+R := by
    unfold A R; have hc:bCenter w=bCenter u:=rfl;rw [hc];ring
  rw [hL,hR]
  have heq : L-R = C 2*((aLowShift u (aNcoeff (aEdgeK u) τ)).comp (X+C (bCenter u))) := by
    unfold L R
    change (aLowShift u (v+aNcoeff (aEdgeK u) τ)).comp (X+C (bCenter u))-
      (aLowShift u (v-aNcoeff (aEdgeK u) τ)).comp (X+C (bCenter u))=_
    rw [aLowShift_add,aLowShift_sub,add_comp,sub_comp,map_ofNat]
    ring
  have he : ((A+L)-C ((A+L).coeff 0))-((A+R)-C ((A+R).coeff 0)) =
      (L-R)-C ((L-R).coeff 0) := by
    simp only [coeff_add,coeff_sub,map_sub,map_add]
    ring
  rw [he,heq,aLowShift_ncoeff,add_comp,mul_comp,mul_comp,C_comp,C_comp,aHalfK_centered_shift,X_comp]
  have hK:(aHalfKCentered u).coeff 0=0 := by
    unfold aHalfKCentered aN eplusPoly H_drop T_drop Q_poly S_poly
    simp [coeff_X_pow]
  simp only [coeff_C_mul,coeff_add,coeff_X_zero,coeff_C_zero,hK,zero_add]
  simp only [map_mul,map_add]
  have hc: C (1/2:ℝ)*C 2=(1:ℝ[X]) := by rw [←map_mul];norm_num
  calc
    _=(C (1/2:ℝ)*C 2)*(C (Real.sqrt τ)*aHalfKCentered u+C ((Real.sqrt τ)⁻¹)*X) := by ring
    _=_:=by rw [hc,one_mul]""".encode(), """  let w := aHalfNorm u v (aEdgeK u) τ
  have same (p : Fin 5 → ℝ) : aLowShift w p=aLowShift u p := by
    have hx : normX .square16 w=normX .square16 u :=
      aHalfNorm_first7 u v (aEdgeK u) τ 1 (by decide)
    have hs : normS .square16 w=normS .square16 u :=
      aHalfNorm_first7 u v (aEdgeK u) τ 2 (by decide)
    have hq : normQ .square16 w=normQ .square16 u :=
      aHalfNorm_first7 u v (aEdgeK u) τ 3 (by decide)
    have hh : normH .square16 w=normH .square16 u :=
      aHalfNorm_first7 u v (aEdgeK u) τ 4 (by decide)
    have ht : normT .square16 w=normT .square16 u :=
      aHalfNorm_first7 u v (aEdgeK u) τ 5 (by decide)
    rw [aLowShift,aLowShift,hx,hs,hq,hh,ht]
  have hvl : (![w 15,w 16,w 17,w 18,w 19]:Fin 5→ℝ)=v+aNcoeff (aEdgeK u) τ := by
    funext i
    fin_cases i <;> rfl
  have hvr : (![w 20,w 21,w 22,w 23,w 24]:Fin 5→ℝ)=v-aNcoeff (aEdgeK u) τ := by
    funext i
    fin_cases i <;> rfl
  have drop (P M D R:ℝ[X]) :
      C (1/2:ℝ)*(((P+(D+R)-M)-C ((P+(D+R)-M).coeff 0))-
        ((P+(D-R)-M)-C ((P+(D-R)-M).coeff 0)))=R-C (R.coeff 0) := by
    simp only [coeff_add,coeff_sub,map_sub,map_add]
    have hc : C (1/2:ℝ)*C 2=(1:ℝ[X]) := by rw [←map_mul];norm_num
    calc
      _=(C (1/2:ℝ)*C 2)*(R-C (R.coeff 0)) := by
        rw [show (C (2:ℝ):ℝ[X])=2 by rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];ring]
        ring
      _=_ := by rw [hc,one_mul]
  have center (K:ℝ[X]) (a b d e:ℝ) (h:K.coeff 0=0) :
      (C a*(K+C d)+C b*(X+C e))-C ((C a*(K+C d)+C b*(X+C e)).coeff 0)=C a*K+C b*X := by
    simp only [coeff_add,coeff_C_mul,coeff_X_zero,coeff_C_zero,h,zero_add,map_add,map_mul]
    ring
  have hK : (aHalfKCentered u).coeff 0=0 := by
    unfold aHalfKCentered aN eplusPoly H_drop T_drop Q_poly S_poly
    simp [coeff_X_pow]
  have hc : bCenter w=bCenter u := rfl
  change aActualDifference w=_
  unfold aActualDifference
  dsimp only
  rw [hvl,hvr,hc,same,same,aLowShift_add,aLowShift_sub,add_comp,sub_comp,drop,
    aLowShift_ncoeff,add_comp,mul_comp,mul_comp,C_comp,C_comp,aHalfK_centered_shift,X_comp]
  exact center _ _ _ _ _ hK""".encode()),
]


SUM_SOURCES["DropUnion.CActualTerminalRepresentation"] = ("Ch4Geom.M051", "eb830c031bdc7474ef5a900ed766d5b7dd9c52a3a4578b0eb84e6a80f2fd8c7f")
SUM_EDITS["DropUnion.CActualTerminalRepresentation"] = [
    ("cTermW_shift", """  change (nb u 4+(C (u 17)*X+C (u 18)*(X*X)+C (u 19)*nb u 3)).comp (X+C (bCenter u))=_
  simp only [add_comp,mul_comp,C_comp,X_comp]
  rw [bCenter_octic,bCenter_quartic]
  unfold cTermW eplusPoly S_poly
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring""".encode(), """  have sum (H:ℝ[X]) (a b c h4 h2 h1 h0 d:ℝ) :
      H+C h4*Q_poly+C h2*S_poly+C h1*X+C h0+
        (C a*(X+C d)+C b*((X+C d)*(X+C d))+
          C c*(Q_poly-C (6*d^2)*S_poly-C (8*d^3)*X-C (3*d^4))) =
      H+eplusPoly (h4+c) (h2+b-6*c*d^2) (h1+a+2*b*d-8*c*d^3)+
        C (h0+a*d+b*d^2-3*c*d^4) := by
    unfold eplusPoly S_poly
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have h : normH .product24 u=nb u 4 := bNorm_common_poly .product24 u 4 (by decide)
  have q : normQ .product24 u=nb u 3 := bNorm_common_poly .product24 u 3 (by decide)
  have x : normX .product24 u=X := by
    exact (bNorm_common_poly .product24 u 1 (by decide)).trans rfl
  have s : normS .product24 u=X*X := by
    exact (bNorm_common_poly .product24 u 2 (by decide)).trans rfl
  unfold normLower3
  rw [h,q,x,s]
  simp only [add_comp,mul_comp,C_comp,X_comp]
  rw [bCenter_octic,bCenter_quartic]
  exact sum (H_drop (bCenteredPrefix u)) (u 17) (u 18) (u 19)
    (bCenteredH4 u) (bCenteredH2 u) (bCenteredH1 u) (bCenteredH0 u) (bCenter u)""".encode()),
    ("cLow12_mem", """  change aLowShift u v∈normPrefixPoly6 .product24 u
  rw [bNorm_common_poly6 .product24]
  rw [←bNorm_common_poly6 .square16]
  exact aLowShift_mem _ _""".encode(), """  unfold cLow12
  rw [←poly_smul,←poly_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (normLower3_mem .product24 u (v 0) (v 1) (v 2))
    (Submodule.smul_mem _ _ (np_mem .product24 u 4 (by decide))))
    (Submodule.smul_mem _ _ (np_mem .product24 u 5 (by decide)))""".encode()),
    ("cActualTerminal_repr", """  intro p P Z
  let a:Fin 5→ℝ := ![u 20,u 21,u 22,u 23,u 24]
  let rawP:=normPolyBasis25 .product24 u 6
  let U:=V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X])
  let L:=rawP.comp (X+C (bCenter u))+(cLow12 u a).comp (X+C (bCenter u))-P
  have hlow:(cLow12 u a).comp (X+C (bCenter u))∈V_sub p := by
    rw [←bCenter_prefix_span,←actual_prefixSpan_common6 .product24 u]
    exact Submodule.mem_map_of_mem (cLow12_mem u a)
  have hL:L∈V_sub p := by
    unfold L
    have hdiff:=cProjectorFifth_diff_raw u
    convert Submodule.add_mem _ hdiff hlow using 1 ; ring
  let v:=L-C (L.coeff 0)
  have hv:v∈VPlus_sub p := aV_split_constant _ hL
  let c:=bCenteredH0 u+u 17*bCenter u+u 18*bCenter u^2-3*u 19*bCenter u^4
  let w:=cTermW u
  have heq : (normPolyBasis25 .product24 u 7).comp (X+C (bCenter u))=
      (P+L)*(H_drop p+w+C c) := by
    have hform:normPolyBasis25 .product24 u 7=(rawP+cLow12 u a)*(normH .product24 u+normLower3 .product24 u (u 17) (u 18) (u 19)) := by
      change (normH .product24 u+C (u 17)*normX .product24 u+C (u 18)*normS .product24 u+C (u 19)*normQ .product24 u)*
        (rawP+C (u 20)*normX .product24 u+C (u 21)*normS .product24 u+C (u 22)*normQ .product24 u+C (u 23)*normH .product24 u+C (u 24)*normT .product24 u)=_
      unfold cLow12 normLower3 a
      simp;ring
    rw [hform]
    rw [mul_comp,add_comp,cTermW_shift]
    unfold L; ring
  have hpU:P∈U := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hLUV:L∈U := Submodule.mem_sup_left hL
  have hH: H_drop p+w∈V_sub p := Submodule.add_mem _ (Submodule.subset_span ⟨4,rfl⟩)
    (aEPlus_le_V _ (cTermW_mem u))
  have hRaw:(normPolyBasis25 .product24 u 7).comp (X+C (bCenter u))-cTerminal p P v w∈U := by
    rw [heq,cTerminal]
    have he:(P+L)*(H_drop p+w+C c)-(P+v)*(H_drop p+w)=
        C c*(P+L)+C (L.coeff 0)*(H_drop p+w) := by unfold v;ring
    rw [he,←poly_smul,←poly_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hpU hLUV))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left hH))
  have hc:=acProjectorCenter_cross .product24 _ u
    (acCanonical_cross_lower_diff .product24 .product24 u (actual_norm_pivot_det .product24 u))
  have hCanon:=cShiftOld_span_le u (Submodule.mem_map_of_mem (actual_last_canonical_div .product24 u))
  change ((normPolyBasis25 .product24 u 7-vecPoly32 (acCanonicalBasis .product24 (normProj25 .product24 u) 7)).comp
    (X+C (bCenter u)))∈U at hCanon
  rw [sub_comp] at hCanon
  have hcZ:Z=(vecPoly32 (acCanonicalBasis .product24 (normProj25 .product24 u) 7)).comp (X+C (bCenter u)) := by
    unfold Z cProjectorLastPoly;rw [hc]
  refine ⟨v,hv,?_⟩
  rw [hcZ]
  have hh:=Submodule.sub_mem _ hRaw hCanon
  convert hh using 1
  ring""".encode(), """  intro p P Z
  let a:Fin 5→ℝ := ![u 20,u 21,u 22,u 23,u 24]
  let rawP:=normPolyBasis25 .product24 u 6
  let U:=V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X])
  let L:=rawP.comp (X+C (bCenter u))+(cLow12 u a).comp (X+C (bCenter u))-P
  have hlow:(cLow12 u a).comp (X+C (bCenter u))∈V_sub p := by
    rw [←bCenter_prefix_span,←actual_prefixSpan_common6 .product24 u]
    exact Submodule.mem_map_of_mem (cLow12_mem u a)
  have hL:L∈V_sub p := by
    unfold L
    have hdiff:=cProjectorFifth_diff_raw u
    have reorder (a b p : ℝ[X]) : a+b-p=a-p+b := by abel
    rw [reorder]
    exact Submodule.add_mem _ hdiff hlow
  let v:=L-C (L.coeff 0)
  have hv:v∈VPlus_sub p := aV_split_constant _ hL
  let c:=bCenteredH0 u+u 17*bCenter u+u 18*bCenter u^2-3*u 19*bCenter u^4
  let w:=cTermW u
  have heq : (normPolyBasis25 .product24 u 7).comp (X+C (bCenter u))=
      (P+L)*(H_drop p+w+C c) := by
    have hform:normPolyBasis25 .product24 u 7=(rawP+cLow12 u a)*(normH .product24 u+normLower3 .product24 u (u 17) (u 18) (u 19)) := by
      exact normLast_high .product24 u (by decide)
    rw [hform]
    rw [mul_comp,add_comp,cTermW_shift]
    have expand (p a b : ℝ[X]) : p+(a+b-p)=a+b := by abel
    unfold L
    rw [expand]
  have hpU:P∈U := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hLUV:L∈U := Submodule.mem_sup_left hL
  have hH: H_drop p+w∈V_sub p := Submodule.add_mem _ (Submodule.subset_span ⟨4,rfl⟩)
    (aEPlus_le_V _ (cTermW_mem u))
  have hRaw:(normPolyBasis25 .product24 u 7).comp (X+C (bCenter u))-cTerminal p P v w∈U := by
    rw [heq,cTerminal]
    have he:(P+L)*(H_drop p+w+C c)-(P+v)*(H_drop p+w)=
        C c*(P+L)+C (L.coeff 0)*(H_drop p+w) := by
      have expand (a b t e f : ℝ[X]) :
          (a+b)*(t+e)-(a+(b-f))*t=e*(a+b)+f*t := by ring
      exact expand P L (H_drop p+w) (C c) (C (L.coeff 0))
    rw [he,←poly_smul,←poly_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hpU hLUV))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left hH))
  have hc:=acProjectorCenter_cross .product24 _ u
    (acCanonical_cross_lower_diff .product24 .product24 u (actual_norm_pivot_det .product24 u))
  have hCanon:=cShiftOld_span_le u (Submodule.mem_map_of_mem (actual_last_canonical_div .product24 u))
  change ((normPolyBasis25 .product24 u 7-vecPoly32 (acCanonicalBasis .product24 (normProj25 .product24 u) 7)).comp
    (X+C (bCenter u)))∈U at hCanon
  rw [sub_comp] at hCanon
  have hcZ:Z=(vecPoly32 (acCanonicalBasis .product24 (normProj25 .product24 u) 7)).comp (X+C (bCenter u)) := by
    unfold Z cProjectorLastPoly;rw [hc]
  refine ⟨v,hv,?_⟩
  rw [hcZ]
  have hh:=Submodule.sub_mem _ hRaw hCanon
  have expand (a b d : ℝ[X]) : (a-b)-(a-d)=d-b := by abel
  rw [expand] at hh
  exact hh""".encode()),
]

SUM_SOURCES["ActualACGuardedUnion"] = ("Ch4Geom.M065", "f387588608dcbdaf358ea97c4fdb382183d62c15fc6da81ac7882baa6b8fc769")
SUM_EDITS["ActualACGuardedUnion"] = [
    ("acShiftedFrame_pivot_nonzero", """  let G:=acCenteredFrame p M Y
  let H:=acShiftedFrame t p M Y
  have hG:LinearIndependent ℝ G:=acCenteredFrame_independent _ _ _ hD hd hd32 hM hm hy
  have hH:LinearIndependent ℝ H:=hG.map' (shiftVecLin (-t)) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj _))
  have he:affineSpaceProj (-t) (acCenteredProj p M Y)=projOfFrame (gramSchmidt8 H):=
    affineSpaceProj_basis _ G hG
  obtain ⟨hFr,hspan⟩:=span_gramSchmidt8 hH
  have hfix:∀ i,matVec33 (projOfFrame (gramSchmidt8 H)) (H i)=H i:=by
    intro i
    rw [←mem_subspaceOfProj_iff,subspaceOfProj_projOfFrame hFr,hspan]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨hdiag,htri⟩:=acShiftedFrame_tri t p M Y s hM hm hY hy
  rw [he]
  apply pivotBlock8_det_ne_of_basis _ ⟨_,hFr,rfl⟩ hfix
  have ht:(pivotEvalBasis8 (shapePiv8 s) H).IsUpperTriangular:=by
    intro i j hij;exact htri j i hij
  rw [Matrix.det_of_isUpperTriangular ht]
  change (∏ i:Fin 8,H i (shapePiv8 s i))≠0
  have hone:(∏ i:Fin 8,H i (shapePiv8 s i))=1:=by
    apply Finset.prod_eq_one
    intro i _
    exact hdiag i
  rw [hone]
  exact one_ne_zero""".encode(), """  let G:=acCenteredFrame p M Y
  let H:Fin 8→E32:=(shiftVecLin (-t)) ∘ G
  have hG:LinearIndependent ℝ G:=acCenteredFrame_independent _ _ _ hD hd hd32 hM hm hy
  have hH:LinearIndependent ℝ H:=hG.map' (shiftVecLin (-t)) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj _))
  have he:affineSpaceProj (-t) (acCenteredProj p M Y)=projOfFrame (gramSchmidt8 H):=
    affineSpaceProj_basis _ G hG
  obtain ⟨hFr,hspan⟩:=span_gramSchmidt8 hH
  have hfix:∀ i,matVec33 (projOfFrame (gramSchmidt8 H)) (H i)=H i:=by
    intro i
    rw [←mem_subspaceOfProj_iff,subspaceOfProj_projOfFrame hFr,hspan]
    exact Submodule.subset_span ⟨i,rfl⟩
  have terms (i:Fin 8) : ∃ P:ℝ[X], G i=polyToE32 P ∧
      HasCap (wirePivotDeg s i) P ∧ P.coeff (wirePivotDeg s i)=1 := by
    have one0 : (1:ℝ[X]).coeff 0=1 := by simp
    have x1 : (X:ℝ[X]).coeff 1=1 := by simp
    have sq : S_poly.coeff 2=1 := by simp [S_poly]
    have qq : Q_poly.coeff 4=1 := by simp [Q_poly]
    cases s <;> fin_cases i <;> first
      | exact ⟨1,rfl,hasCap_one,one0⟩
      | exact ⟨X,rfl,hasCap_X,x1⟩
      | exact ⟨S_poly,rfl,hasCap_S,sq⟩
      | exact ⟨Q_poly,rfl,hasCap_Q,qq⟩
      | exact ⟨H_drop p,rfl,hasCap_H p,coeff_H_8 p⟩
      | exact ⟨T_drop p,rfl,hasCap_T p,coeff_T_12 p⟩
      | exact ⟨M,rfl,hM,hm⟩
      | exact ⟨Y,rfl,hY,hy⟩
  have entry (i:Fin 8) : H i (shapePiv8 s i)=1 ∧
      ∀ j:Fin 8, i < j → H i (shapePiv8 s j)=0 := by
    obtain ⟨P,r,hc,hp⟩:=terms i
    have hc32:=hasCap_mono ((wirePolyBasis35_triangular s 0).2.1 i) hc
    have heq : H i=polyToE32 (P.comp (X+C (-t))) := by
      change shiftVec32 (-t) (G i)=_
      rw [r,shiftVec32_poly _ hc32]
    rw [heq]
    exact ⟨shiftPoly_monicTop hc hp (-t),fun j h =>
      (shiftPoly_cap hc (-t)) _ ((wirePolyBasis35_triangular s 0).1 h)⟩
  rw [he]
  apply pivotBlock8_det_ne_of_basis _ ⟨_,hFr,rfl⟩ hfix
  have ht:(pivotEvalBasis8 (shapePiv8 s) H).IsUpperTriangular:=by
    intro i j hij;exact (entry j).2 i hij
  rw [Matrix.det_of_isUpperTriangular ht]
  change (∏ i:Fin 8,H i (shapePiv8 s i))≠0
  have hone:(∏ i:Fin 8,H i (shapePiv8 s i))=1:=by
    apply Finset.prod_eq_one
    intro i _
    exact (entry i).1
  rw [hone]
  exact one_ne_zero""".encode()),
]

SUM_SOURCES["ActualOpenChartFlatBall"] = ("Ch4Geom.M055", "325f2d0302984a767a8956b890da80ca3b698fce930a11f3b3495cde20370427")
SUM_EDITS["ActualOpenChartFlatBall"] = [
    ("actual_open_chart_flat_ball", r"""  classical
  let Z:Set FlatActualUnionPoint:={R|w R=0} \ {P x}
  have hZ:Z.Finite:=hF.subset Set.sdiff_subset
  let G:Set FlatActualUnionPoint := Zᶜ ∩
    (Subtype.val ⁻¹' Gr8Pi31)ᶜ ∩ G₀
  have hG:IsOpen G:=((hZ.isClosed.isOpen_compl).inter
    ((isClosed_Gr8Pi31.preimage continuous_subtype_val).isOpen_compl)).inter hG₀
  have hxG:P x∈G:=by
    refine ⟨⟨?_,hxdrop⟩,hxG₀⟩
    intro h
    exact h.2 (mem_singleton _)
  let S:Set FlatLocal25:=U∩P ⁻¹' G
  have hS:IsOpen S:=hP.isOpen_inter_preimage hU hG
  obtain ⟨R,hR,hball⟩:=Metric.isOpen_iff.mp hS x (show x∈S from ⟨hx,hxG⟩)
  refine ⟨R/4,by positivity,?_⟩
  intro y hy
  let r:=R/2
  have hr:0<r:=by dsimp [r]; positivity
  have hxy:‖x-y‖<r/2:=by
    have h:=Metric.mem_ball.mp hy
    rw [dist_comm,dist_eq_norm] at h
    dsimp [r]
    linarith
  have hSB:closedBall y r⊆S:=by
    intro z hz
    apply hball
    have ht:=dist_triangle z y x
    have h:=Metric.mem_closedBall.mp hz
    have hy':=Metric.mem_ball.mp hy
    apply Metric.mem_ball.mpr
    dsimp [r] at h
    linarith
  have hUB:closedBall y r⊆U:=hSB.trans inter_subset_left
  let T:Set FlatActualUnionPoint:=P '' closedBall y r
  have hclosed:IsClosed T:=((isCompact_closedBall y r).image_of_continuousOn (hP.mono hUB)).isClosed
  have hTV:T⊆V:=by
    rintro _ ⟨z,hz,rfl⟩
    exact hPV (hUB hz)
  have hψT:ContinuousOn ψ T:=hψ.mono hTV
  have hbLeft:∀ z∈closedBall y r,ψ (P z)=z:=fun z hz=>hleft z (hUB hz)
  have hbBoundary:∀ A∈frontier T,‖ψ A-y‖=r:=by
    intro A hA
    have hAT:A∈T:=by
      have hh:=frontier_subset_closure hA
      rwa [hclosed.closure_eq] at hh
    obtain ⟨z,hz,hzA⟩:=hAT
    have hψz:ψ A=z:=by rw [←hzA,hbLeft z hz]
    have hle:‖ψ A-y‖≤r:=by rw [hψz,←dist_eq_norm];exact Metric.mem_closedBall.mp hz
    apply le_antisymm hle
    by_contra! hlt
    let I:Set FlatActualUnionPoint:=V∩ψ ⁻¹' ball y r
    have hI:IsOpen I:=hψ.isOpen_inter_preimage hV Metric.isOpen_ball
    have hAV:A∈V:=hzA ▸ hPV (hUB hz)
    have hAI:A∈I:=⟨hAV,Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩
    have hIT:I⊆T:=by
      intro B hB
      exact ⟨ψ B,Metric.ball_subset_closedBall hB.2,hright B hB.1⟩
    have hinter:A∈interior T:=(interior_maximal hIT hI) hAI
    exact hA.2 hinter
  have hdrop:∀ A∈T,A.val∉Gr8Pi31:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hSB hz).2.1.2
  have hguard:∀ A∈T,A∈G₀:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hSB hz).2.2
  have hzero:∀ z∈closedBall y r,w (P z)=0↔z=x:=by
    intro z hz
    constructor
    · intro hz'
      have he:P z=P x:=by
        by_contra hne
        exact (hSB hz).2.1.1 ⟨hz',hne⟩
      rw [←hleft z (hUB hz),he,hleft x hx]
    · rintro rfl;exact hxz
  exact ⟨r,hr,hxy,hUB,T,rfl,hclosed,hψT,hbLeft,hbBoundary,hdrop,hguard,hzero⟩""".encode(), r"""  classical
  let Z:Set FlatActualUnionPoint:={R|w R=0} \ {P x}
  have hZ:Z.Finite:=hF.subset Set.sdiff_subset
  let G:Set FlatActualUnionPoint := Zᶜ ∩
    (Subtype.val ⁻¹' Gr8Pi31)ᶜ ∩ G₀
  have hG:IsOpen G:=((hZ.isClosed.isOpen_compl).inter
    ((isClosed_Gr8Pi31.preimage continuous_subtypeVal).isOpen_compl)).inter hG₀
  have hxG:P x∈G:=by
    refine ⟨⟨?_,hxdrop⟩,hxG₀⟩
    intro h
    exact h.2 (mem_singleton _)
  let S:Set FlatLocal25:=U∩P ⁻¹' G
  have hS:IsOpen S:=hP.isOpen_inter_preimage hU hG
  obtain ⟨R,hR,hball⟩:=Metric.isOpen_iff.mp hS x (show x∈S from ⟨hx,hxG⟩)
  refine ⟨R/4,by positivity,?_⟩
  intro y hy
  let r:=R/2
  have hr:0<r:=by dsimp [r]; positivity
  have hxy:‖x-y‖<r/2:=by
    have h:=Metric.mem_ball.mp hy
    rw [dist_comm,dist_eq_norm] at h
    dsimp [r]
    linarith
  have hSB:closedBall y r⊆S:=by
    intro z hz
    apply hball
    have ht:=dist_triangle z y x
    have h:=Metric.mem_closedBall.mp hz
    have hy':=Metric.mem_ball.mp hy
    apply Metric.mem_ball.mpr
    dsimp [r] at h
    linarith
  have hUB:closedBall y r⊆U:=hSB.trans inter_subset_left
  let T:Set FlatActualUnionPoint:=P '' closedBall y r
  have hclosed:IsClosed T:=((isCompact_closedBall y r).image_of_continuousOn (hP.mono hUB)).isClosed
  have hTV:T⊆V:=by
    rintro _ ⟨z,hz,rfl⟩
    exact hPV (hUB hz)
  have hψT:ContinuousOn ψ T:=hψ.mono hTV
  have hbLeft:∀ z∈closedBall y r,ψ (P z)=z:=fun z hz=>hleft z (hUB hz)
  have hbBoundary:∀ A∈frontier T,‖ψ A-y‖=r:=by
    intro A hA
    have hAT:A∈T:=by
      have hh:=frontier_subset_closure hA
      rwa [hclosed.closure_eq] at hh
    obtain ⟨z,hz,hzA⟩:=hAT
    have hψz:ψ A=z:=by rw [←hzA,hbLeft z hz]
    have hle:‖ψ A-y‖≤r:=by rw [hψz,←dist_eq_norm];exact Metric.mem_closedBall.mp hz
    apply le_antisymm hle
    by_contra! hlt
    let I:Set FlatActualUnionPoint:=V∩ψ ⁻¹' ball y r
    have hI:IsOpen I:=hψ.isOpen_inter_preimage hV Metric.isOpen_ball
    have hAV:A∈V:=hzA ▸ hPV (hUB hz)
    have hAI:A∈I:=⟨hAV,Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩
    have hIT:I⊆T:=by
      intro B hB
      exact ⟨ψ B,Metric.ball_subset_closedBall hB.2,hright B hB.1⟩
    have hinter:A∈interior T:=(interior_maximal hIT hI) hAI
    exact hA.2 hinter
  have hdrop:∀ A∈T,A.val∉Gr8Pi31:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hSB hz).2.1.2
  have hguard:∀ A∈T,A∈G₀:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hSB hz).2.2
  have hzero:∀ z∈closedBall y r,w (P z)=0↔z=x:=by
    intro z hz
    constructor
    · intro hz'
      have he:P z=P x:=by
        by_contra hne
        exact (hSB hz).2.1.1 ⟨hz',hne⟩
      rw [←hleft z (hUB hz),he,hleft x hx]
    · rintro rfl;exact hxz
  exact ⟨r,hr,hxy,hUB,T,rfl,hclosed,hψT,hbLeft,hbBoundary,hdrop,hguard,hzero⟩""".encode()),
]

def proof_locations(body, module):
    out = []
    for name, old, checked in SUM_EDITS[module]:
        require(body.count(checked) == 1, "missing or ambiguous " + name)
        pos = body.index(checked)
        require(body[:pos].endswith(b" := by\n"), "boundary " + name)
        tail = b"\n#print axioms centered_actual_B_dense\n" if name == "centered_actual_B_dense" else b"\n\n"
        require(body[pos + len(checked):].startswith(tail), "end " + name)
        out.append({"name": name, "begin": pos, "old": digest(old), "checked": digest(checked)})
    return out


def recover_body(module, group, span, body):
    if module in SUM_SOURCES:
        require((group, span["source"]) == SUM_SOURCES[module], "endpoint source")
        locations = proof_locations(body, module)
        require(span.get("specialization") == locations, "endpoint proof locations")
        for info, (_, old, checked) in reversed(list(zip(locations, SUM_EDITS[module]))):
            pos = info["begin"]
            require(body[pos:pos + len(checked)] == checked, "endpoint replacement")
            body = body[:pos] + old + body[pos + len(checked):]
        return body
    if module == AC_INPUT:
        require(group == "Ch4Geom.M019" and span["source"] == AC_SHA, "shared A and C basis")
        require(span.get("specialization") == {"begin": body.find(CHECKED_AC),
                    "old": digest(ORIGINAL_AC), "checked": digest(CHECKED_AC)},
                "A and C center proof record")
        require(body.count(CHECKED_AC) == 1 and ORIGINAL_AC not in body,
                "A and C basis proof")
        return body.replace(CHECKED_AC, ORIGINAL_AC)
    if module == SEAM_INPUT:
        require(group == "Ch4Geom.M013" and span["source"] == SEAM_SHA, "seam input")
        require(span.get("specialization") == seam_changes(body), "seam proof locations")
        for old, checked in SEAM_PROOFS:
            require(body.count(checked) == 1 and old not in body, "seam proof bytes")
            body = body.replace(checked, old)
        return body
    if module == PREFIX_INPUT:
        require(group == "Ch4Geom.M010" and span["source"] == PREFIX_SHA, "prefix input")
        require(span.get("specialization") == {"begin": body.find(CHECKED_PREFIX),
                    "old": digest(ORIGINAL_PREFIX), "checked": digest(CHECKED_PREFIX)},
                "prefix specialization record")
        require(body.count(CHECKED_PREFIX) == 1 and ORIGINAL_PREFIX not in body,
                "prefix specialization proof")
        return body.replace(CHECKED_PREFIX, ORIGINAL_PREFIX)
    if module != CENTER_INPUT:
        require("specialization" not in span, "unknown substitution")
        return body
    require(group == "Ch4Geom.M007" and span["source"] == CENTER_SHA, "basis input")
    require(span.get("specialization") == {"begin": body.find(CHECKED_CENTER),
                "old": digest(ORIGINAL_CENTER), "checked": digest(CHECKED_CENTER)},
            "basis specialization record")
    require(body.count(CHECKED_CENTER) == 1 and ORIGINAL_CENTER not in body,
            "basis specialization proof")
    return body.replace(CHECKED_CENTER, ORIGINAL_CENTER)


def reassemble(rows, sources):
    groups = rows["groups"]
    table = {}
    owner = {}
    for key, record in groups.items():
        require(key.startswith("Ch4Geom.") and IDENT.fullmatch(key), key)
        require(record["spans"], key)
        for n in record["spans"]:
            require(n not in owner and IDENT.fullmatch(n), n)
            owner[n] = key
    require(len(owner) == 487, "physical source inventory")
    require(len({k for k in groups if groups[k]["module"] in (True, False)}) == len(groups), "module mode")
    require(sum(1 for n in owner if groups[owner[n]]["module"]) == 341, "module count")
    for key, record in groups.items():
        raw = sources[key]
        require(digest(raw) == record["sha256"], key)
        modular = record["module"]
        prefix = "public import " if modular else "import "
        head = ("module\n" if modular else "") + "".join(prefix + m + "\n" for m in record["imports"])
        assembled = bytearray(head.encode())
        seen, names, imported = set(), set(), []
        for i, (n, section) in enumerate(record["spans"].items(), 1):
            label = "PhysicalPart" + str(i)
            assembled.extend(("\n-- Source " + n + "\nsection " + label + "\n").encode())
            left, right = section["begin"], section["end"]
            require(len(assembled) == left < right <= len(raw), n)
            header = section["header"]
            require(HEADER.fullmatch(header), n)
            require(header.startswith("module\n") == modular, n)
            require(all(not line or line == "module" or line.startswith(prefix)
                        for line in header.splitlines()), n)
            for d in IMPORT.findall(header):
                if d in seen:
                    continue
                mapped = owner.get(d, d)
                require(mapped != key, f"{n} original forward import")
                if mapped not in imported:
                    imported.append(mapped)
            body = raw[left:right]
            text = body.decode("utf8")
            require(not FORBIDDEN.search(text), f"{n} imported module within proof body")
            local = set(DUP.findall(text))
            require(names.isdisjoint(local), f"{n} duplicate declaration in group")
            names.update(local)
            restored = header.encode("utf8") + recover_body(n, key, section, body)
            require(digest(restored) == section["source"], f"{n} original proof hash")
            table[n] = restored
            assembled.extend(body)
            assembled.extend(("\n" + ("end\n" if modular else "") + "end " + label + "\n").encode())
            assembled.extend(BRIDGES.get(n, '').encode())
            seen.add(n)
        require(record["imports"] == imported, f"{key} import graph")
        require(bytes(assembled) == raw, f"{key} section assembly")
    require(set(rows["consumers"]) == {"Ch4.RelativeSection", "Prop47OriginalUnframedCoverage"},
            "physical proof consumers")
    for key, item in rows["consumers"].items():
        raw = sources[key]
        old, new = item["from"], item["to"]
        require(owner[old] == new, f"{key} owner")
        target = ("import " + new + "\n").encode()
        require(raw.count(target) == 1, key)
        original = raw.replace(target, ("import " + old + "\n").encode(), 1)
        require(digest(original) == item["source"], f"{key} original consumer hash")
    check_zero_action(groups, table)
    return table


def verify_geometry(here, pack, sources):
    link = pack["geometry"]
    raw = (here / "Evidence" / "geometry.json").read_bytes().replace(b"\r\n", b"\n")
    require(digest(raw) == link["sha256"], "physical source inventory")
    rows = json.loads(raw)
    table = reassemble(rows, sources)
    require(set(rows["groups"]) == {m for m in sources if m.startswith("Ch4Geom.")}, "group coverage")
    require(set(rows["groups"]) <= set(pack["local_replays"]), "group replays")
    targets = [n for k in link["audits"] for n in pack["audits"][k]["targets"]]
    require(len(targets) == len(set(targets)) and set(targets) == set(rows["groups"]), "group audits")
    names = {k: digest(v) for k, v in table.items()}
    require(link["originals"] == names, "original source identities")
    require(set(table).isdisjoint(sources), "mixed original and grouped graph")

def main():
    """Recover the ungrouped inputs in an explicitly named new directory."""
    import argparse
    from pathlib import Path
    import sys
    sys.dont_write_bytecode = True
    import replay
    parser = argparse.ArgumentParser(description=main.__doc__)
    parser.add_argument("--repository", type=Path, default=replay.HERE.parent.parent)
    parser.add_argument("--recover", type=Path, required=True)
    args = parser.parse_args()
    pack, _, sources = replay.load_packet(args.repository.resolve())
    records = replay.read(replay.HERE / "Evidence" / "geometry.json")
    original = reassemble(records, sources)
    require(set(original) == set(pack["geometry"]["originals"]), "original source list")
    target = args.recover.resolve()
    target.mkdir(parents=True, exist_ok=False)
    for module in sorted(original):
        filename = target / replay.module_path(module)
        require(filename.resolve().is_relative_to(target), "module path")
        filename.parent.mkdir(parents=True, exist_ok=True)
        with filename.open("xb") as f:
            f.write(original[module])
        require(digest(filename.read_bytes()) == pack["geometry"]["originals"][module], module)
    print(f"Recovered and checked {len(original)} original geometric proof files.")


if __name__ == "__main__":
    main()
