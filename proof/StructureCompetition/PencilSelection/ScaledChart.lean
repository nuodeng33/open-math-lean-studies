module

public import StructureCompetition.PencilSelection.RootChecks

/-!
# Weights of the chart after restoring the quartic scale

PENCIL-SELECTION.md §2. The base, linear and top entries use
respective leading weights eight, four and zero. Multiplying the
parameter by the fourth power of the dilation makes all rows agree.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def scaledEntry (s : ℝ) (n : ℕ) (E : Entry) : Entry :=
  ⟨s^n*E.p,(s^(n+6)*E.b.1,s^(n+7)*E.b.2),
    (s^(n+10)*E.z.1,s^(n+11)*E.z.2),s^(n+13)*E.w⟩

def scaledChart (s : ℝ) (D : Chart) : Chart :=
  ⟨s^4*D.r,(s^6*D.beta.1,s^7*D.beta.2),scaledEntry s 4 D.linear,scaledEntry s 8 D.base⟩

theorem scaled_u (s : ℝ) (P : Prefix) : (scaledPrefix s P).u = s^2*P.u := by
  simp only [Prefix.u,scaledPrefix]
  ring

theorem scaled_v (s : ℝ) (P : Prefix) : (scaledPrefix s P).v = s^3*P.v := by
  simp only [Prefix.v,scaledPrefix]
  ring

theorem scaled_top (s : ℝ) (P : Prefix) (D : Chart) :
    (scaledChart s D).top (scaledPrefix s P) = scaledEntry s 0 (D.top P) := by
  simp only [Chart.top,scaledChart,scaledEntry,Prefix.drops,scaled_residue,scaled_u,scaled_v,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,crossTerm]
  congr 1 <;> first | ring1 | (ext <;> simp only [Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring)

theorem scaled_fiber (s t : ℝ) (P : Prefix) (D : Chart) :
    (scaledChart s D).fiber (scaledPrefix s P) (s^4*t) =
      scaledEntry s 8 (D.fiber P t) := by
  rw [Chart.fiber,scaled_top,Chart.fiber]
  simp only [combineRows,scaledChart,scaledEntry,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  congr 1 <;> first | ring1 | (ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring)

variable {s : ℝ}

theorem scaled_displacement (hs : s ≠ 0) (P : Prefix) :
    (scaledPrefix s P).displacement = (P.displacement.1/s^3,P.displacement.2/s^2) := by
  simp only [Prefix.displacement,scaled_u,scaled_v,scaled_residue]
  congr 1 <;> field_simp

end
end StructureCompetition.PencilSelection
