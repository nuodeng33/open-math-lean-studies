import SevenResidueMarks
import SevenCenters39

/-! Coordinate reduction for the unordered physical chart. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
open BoxCheck.Four SevenActual
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

abbrev Input (A : Type) := (Fin 11 → A) × (Fin 13 → A) × (Fin 13 → A) × A × A

structure RInput (x : Marks45.Chart) (z : Input K) : Prop where
  frame : ∀ j, FRed (x.1 j) (z.1 j)
  left : ∀ j, FRed (x.2.1 j) (z.2.1 j)
  right : ∀ j, FRed (x.2.2.1 j) (z.2.2.1 j)
  sigma : FRed x.2.2.2.1 z.2.2.2.1
  pi : FRed x.2.2.2.2 z.2.2.2.2

def slopeK (k a b : K) (i : Fin 13) : K :=
  if a = b then (dualMark k 0 i).tangent
  else rev (b-a) * ((dualMark k b i).base - (dualMark k a i).base)

def centerK (k a b : K) : Input K :=
  (frameK k,fun i => if i = 0 then -1-359 else (dualMark k a i).base-a*slopeK k a b i,
    fun i => if i = 0 then 68 else slopeK k a b i,a+b,a*b)

theorem red_secant {y v V : ℝ} {k a b : K}
    (hp : Phi y = 0) (hc : FRed (cubeScale y) k) (hk : k ∈ scales)
    (ha : a = 0 ∨ a ∈ residues) (hb : b = 0 ∨ b ∈ residues)
    (hv : FRed v a) (hV : FRed V b)
    (h : a ≠ b ∨ (a = 0 ∧ b = 0 ∧ v = 0 ∧ V = 0)) (i : Fin 13) :
    FRed (markSlope y v V i) (slopeK k a b i) := by
  rcases h with hne|⟨rfl,rfl,rfl,rfl⟩
  · have he := sub_ne_zero.mpr hne.symm
    have hne' := (hV.sub hv).nonzero he
    rw [markSlope,ite_eq_right (Ne.symm (sub_ne_zero.mp hne')),Pi.smul_apply,smul_eq_mul,
      Pi.sub_apply,slopeK,ite_eq_right hne,rev_eq he]
    exact ((hV.sub hv).inv he).mul
      ((red_mark hV hp hb hc hk i).base.sub (red_mark hv hp ha hc hk i).base)
  rw [slopeK,ite_eq_left rfl]
  exact red_mark_slope hp hc hk i

theorem red_center {y v V : ℝ} {k a b : K}
    (hp : Phi y = 0) (hc : FRed (cubeScale y) k) (hk : k ∈ scales)
    (ha : a = 0 ∨ a ∈ residues) (hb : b = 0 ∨ b ∈ residues)
    (hv : FRed v a) (hV : FRed V b)
    (h : a ≠ b ∨ (a = 0 ∧ b = 0 ∧ v = 0 ∧ V = 0)) :
    RInput (SevenActual.chart y v V) (centerK k a b) := by
  have hs := red_secant hp hc hk ha hb hv hV h
  refine ⟨red_frame hp hc hk,?_,?_,hv.add hV,hv.mul hV⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      simp only [SevenActual.chart,markedChart,centerK,Function.update_self,ite_true]
      exact (FRed.of_nat 1).neg.sub (FRed.root hp)
    simp only [SevenActual.chart,markedChart,centerK,Function.update_of_ne hj,ite_eq_right hj,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact (red_mark hv hp ha hc hk j).base.sub (hv.mul (hs j))
  intro j
  by_cases hj : j = 0
  · subst j
    simp only [SevenActual.chart,markedChart,centerK,Function.update_self,ite_true]
    exact red_tangentSlope hp
  simp only [SevenActual.chart,markedChart,centerK,Function.update_of_ne hj,ite_eq_right hj]
  exact hs j

open MF25.Crossing44.Reconstructed Transition45

def decodeK (u : Fin 3 → K) : Fin 4 → K := Fin.cases 0 u

def siteK (k : K) (u : Fin 3 → K) (i : Site) : Input K :=
  centerK k (decodeK u (labels i).1) (decodeK u (labels i).2)

structure Reduced (z : Roots) (k : K) (u : Fin 3 → K) : Prop where
  hyp : AtRoot z
  kclass : k ∈ scales
  kbase : FRed (cubeScale z.x0) k
  distinct : Function.Injective u
  vals : ∀ i, u i ∈ residues ∧ FRed (finitePos z i) (u i)

theorem reduce_all (z : Roots) (r : AtRoot z) : ∃ k u, Reduced z k u := by
  obtain ⟨k,hk,hr,u,hu,hv⟩ := all_positions z r
  exact ⟨k,u,r,hk,hr,hu,hv⟩

namespace Reduced
variable {z : Roots} {k : K} {u : Fin 3 → K}

theorem decodeR (h : Reduced z k u) (i : Fin 4) :
    FRed (decode z i) (decodeK u i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact FRed.of_nat 0
  exact (h.vals j).2

theorem classes (h : Reduced z k u) (i : Fin 4) :
    decodeK u i = 0 ∨ decodeK u i ∈ residues := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Or.inl rfl
  exact Or.inr (h.vals j).1

theorem decode_injective (h : Reduced z k u) : Function.Injective (decodeK u) := by
  intro i
  refine Fin.cases ?_ (fun a => ?_) i
  · intro j
    refine Fin.cases ?_ (fun b => ?_) j
    · exact fun _ => rfl
    exact fun e => (residue_ne_zero (h.vals b).1 e.symm).elim
  intro j
  refine Fin.cases ?_ (fun b => ?_) j
  · exact fun e => (residue_ne_zero (h.vals a).1 e).elim
  exact fun e => congrArg Fin.succ (h.distinct e)

theorem positions (h : Reduced z k u) (i : Site) :
    RInput (sites z i) (siteK k u i) := by
  apply red_center h.hyp.hp h.kbase h.kclass (h.classes _) (h.classes _) (h.decodeR _) (h.decodeR _)
  by_cases he : i = contactSite
  · subst i
    exact Or.inr ⟨rfl,rfl,rfl,rfl⟩
  exact Or.inl (h.decode_injective.ne ((labels_diff i).mpr he))

end Reduced
#print axioms red_center
#print axioms reduce_all
#print axioms Reduced.positions
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
