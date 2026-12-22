module

public import StructureCompetition.PencilSelection.PolarPositions

/-!
# A positive parameter for the common polar chart

CUBIC-LINE.md (2). Write M = T+m. The offsets m, N and K
have four free coordinates and R has leading octic coefficient
one. The positive parameter t ranges over all square roots of
positive chart parameters κ.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure PolarFrame (P : Prefix) (m N R K : ℝ[X]) (t : ℝ) : Prop where
  center : m ∈ slots P
  split : N ∈ slots P
  slope : R ∈ slots P
  unit : R.coeff 8 = 1
  cross : K ∈ slots P
  positive : 0 < t

def polarA (P : Prefix) (m N R K : ℝ[X]) (t : ℝ) :=
  (P.T+m)^2-N^2+C (t^2)*(R^2-K^2)

def polarB (P : Prefix) (m N R K : ℝ[X]) := (P.T+m)*R-N*K

def polarOperand (P : Prefix) (m N R K : ℝ[X]) (t : ℝ) :=
  P.T + (m+N+C t*(R+K))

def polarProduct (P : Prefix) (m N R K : ℝ[X]) (t : ℝ) :=
  polarOperand P m N R K t * polarOperand P m (-N) R (-K) t

def PolarPair (P : Prefix) (F G : ℝ[X]) : Prop :=
  ∃ (m N R K : ℝ[X]) (t b : ℝ), PolarFrame P m N R K t ∧
    F-polarA P m N R K t-C b*polarB P m N R K ∈ P.V ∧
    G-polarB P m N R K ∈ P.V

variable {P : Prefix} {m N R K : ℝ[X]} {t : ℝ}

theorem polar_plus (P : Prefix) (m N R K : ℝ[X]) (t : ℝ) :
    polarProduct P m N R K t = polarA P m N R K t+C (2*t)*polarB P m N R K := by
  unfold polarProduct polarOperand polarA polarB
  rw [map_pow,map_mul,map_ofNat]
  ring

theorem polar_minus (P : Prefix) (m N R K : ℝ[X]) (t : ℝ) :
    polarProduct P m N R K (-t) = polarA P m N R K t-C (2*t)*polarB P m N R K := by
  rw [polar_plus,polarA,polarA,neg_sq,mul_neg,map_neg,neg_mul,← sub_eq_add_neg]

theorem PolarFrame.coordinates (h : PolarFrame P m N R K t) :
    ∃ a b c : ℝ, R = P.H+C a*X^4+C b*X^2+C c*X := by
  obtain ⟨r,a,b,c,he⟩ := slots_iff.mp h.slope
  have hu := h.unit
  rw [he] at hu
  have hh : P.H.coeff 8 = 1 := P.octBlock.2
  norm_num [coeff_C_mul,coeff_X_pow,coeff_X,hh] at hu
  exact ⟨a,b,c,by rw [he,hu,map_one,one_mul]⟩

theorem PolarFrame.genuine (h : PolarFrame P m N R K t) (u : ℝ) :
    Genuine P (polarProduct P m N R K u) := by
  have hn (f g : ℝ[X]) (hf : f ∈ slots P) (hg : g ∈ slots P) :
      polarOperand P m f R g u ∈ P.V ∧ monicTwelve (polarOperand P m f R g u) :=
    twelve_input P (slots_upper P ((slots P).add_mem ((slots P).add_mem h.center hf)
      (mul_C_mem _ ((slots P).add_mem h.slope hg))))
  obtain ⟨ha,h₁⟩ := hn N K h.split h.cross
  obtain ⟨hb,h₂⟩ := hn (-N) (-K) ((slots P).neg_mem h.split) ((slots P).neg_mem h.cross)
  exact ⟨_,ha,_,hb,h₁,h₂,rfl⟩

theorem PolarFrame.lower (h : PolarFrame P m N R K t) :
    (polarB P m N R K).Monic ∧ (polarB P m N R K).natDegree = 20 := by
  obtain ⟨_,hm,hd⟩ := twelve_input P (slots_upper P h.center)
  have h₁ := bounded_U P _ (slots_upper P h.slope)
  have h₂ := monic_of_natDegree_le_of_coeff_eq_one _ h₁ h.unit
  have h₃ := natDegree_eq_of_le_of_coeff_ne_zero h₁ (h.unit.trans_ne one_ne_zero)
  have he : ((P.T+m)*R).natDegree = 20 := by rw [hm.natDegree_mul h₂,hd,h₃]
  have hz : (N*K).natDegree < ((P.T+m)*R).natDegree :=
    (natDegree_mul_le.trans (Nat.add_le_add (bounded_U P _ (slots_upper P h.split))
      (bounded_U P _ (slots_upper P h.cross)))).trans_lt (by rw [he];decide)
  exact ⟨(hm.mul h₂).sub_of_left (degree_lt_degree hz),(natDegree_sub_eq_left_of_natDegree_lt hz).trans he⟩

end
end StructureCompetition.PencilSelection
