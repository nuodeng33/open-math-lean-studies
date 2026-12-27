import BRowNatural
import BRowFactors

/-! The original row constructions commute with arbitrary scalar
maps, including the maps to second-direction dual residues. -/
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 780000
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

def mapRowInput (w : RowInput R) : RowInput S :=
  ⟨φ w.a,φ w.b,φ w.d,φ w.f,φ w.g,φ w.x,φ w.t,φ w.u,φ w.c,φ w.s,φ w.r⟩

theorem mapRowInput_zero_x (w : RowInput R) :
    mapRowInput φ {w with x:=0} = {mapRowInput φ w with x:=0} := by
  simp [mapRowInput]

theorem actual_dFactor_scalar_map (T W : R[X]) (t c s r : R) :
    (dFactor T W t c s r).map φ = dFactor (T.map φ) (W.map φ) (φ t) (φ c) (φ s) (φ r) := by
  simp [dFactor]

theorem actual_v_map {Y T : R[X]} (ht : Centered T 12) :
    (vOf Y T).map φ = vOf (Y.map φ) (T.map φ) := by
  unfold vOf
  rw [map_divByMonic _ ht.monic,map_divByMonic _ ht.monic]

theorem actual_p_map {Y T : R[X]} (ht : Centered T 12) :
    (pOf Y T).map φ = pOf (Y.map φ) (T.map φ) := by
  unfold pOf
  rw [map_modByMonic _ ht.monic,map_divByMonic _ ht.monic]

theorem actual_w_map [Nontrivial R] {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    (wOf Y T).map φ = wOf (Y.map φ) (T.map φ) := by
  unfold wOf
  rw [map_divByMonic _ (v_top hy ht).monic,actual_v_map φ ht]

theorem actual_l_map [Nontrivial R] {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    (lOf Y T).map φ = lOf (Y.map φ) (T.map φ) := by
  unfold lOf
  rw [map_modByMonic _ (v_top hy ht).monic,actual_v_map φ ht]

variable [Algebra ℚ R] [Algebra ℚ S]

theorem map_algebra_rat (r : ℚ) : φ (algebraMap ℚ R r) = algebraMap ℚ S r :=
  DFunLike.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S)) r

theorem actual_section_map [Nontrivial R] {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    (sectionT Y w).map φ = sectionT (Y.map φ) (mapRowInput φ w) := by
  let g : R →ₐ[ℚ] S := {φ with commutes' := map_algebra_rat φ}
  exact sectionT_map g hy w

#print axioms actual_w_map
#print axioms actual_section_map
end
end MultiplicationBudget.BRowBridge
