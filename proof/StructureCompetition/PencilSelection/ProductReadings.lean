module

public import StructureCompetition.PencilSelection.MovingInputs

/-!
# The two test equations hold at every moving product

ONE-DIRECTION-SHARED.md §§2–3. The observation of a product modulo
old readouts is computed directly from the ten input coefficients.
Both tests hold even when the leading coefficient vanishes.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {D : Data} {l : Observers} {p q : ℝ[X]}

theorem Scans.inputs (hl : Scans P D l) (r s a b c d e f g h : ℝ) (i : Channel) :
    l i (movingInput D P r a b c d * movingInput D P s e f g h) =
      readChannel i (productTrace (observingGauge P D l) r s a b c d e f g h) := by
  obtain ⟨hb,hm,ha,hc,hd,hp,hi,hj,hx,hy,hz⟩ := hl.cols i
  rw [movingInput_product]
  simp only [← smul_eq_C_mul]
  simp only [map_add,map_smul,smul_eq_mul,hb,hm,ha,hc,hd,hp,hi,hj,hx,hy,
    hl.old i (e_v D (D_S D)),hl.old i (e_v D D.axis_square),hl.axis_X i,
    hl.fourth_square i,hl.cross i,readChannel,productTrace,multiplyTrace]
  ring

theorem Scans.pass (hl : Scans P D l) (hp : oneProduct D.v p) :
    (observe l p).pass (observingGauge P D l) := by
  obtain ⟨x,hx,y,hy,he⟩ := hp
  obtain ⟨r,a,b,c,d,u,rfl⟩ := movingInput_exists P hx
  obtain ⟨s,e,f,g,h,v,rfl⟩ := movingInput_exists P hy
  let M := movingInput D P r a b c d
  let N := movingInput D P s e f g h
  have hm : M ∈ D.v := movingInput_mem D P r a b c d
  have ht : p-M*N ∈ D.v := by
    rw [show p-M*N=p-(M+C u)*(N+C v)+C u*(N+C v)+C v*M by ring]
    exact D.v.add_mem (D.v.add_mem he (mul_C_mem u hy)) (mul_C_mem v hm)
  have hv : observe l p = productTrace (observingGauge P D l) r s a b c d e f g h := by
    refine observe_eq fun i => ?_
    have hz := hl.old i ht
    rw [map_sub,sub_eq_zero] at hz
    exact hz.trans (hl.inputs _ _ _ _ _ _ _ _ _ _ i)
  rw [hv]
  exact product_pass ..

theorem observe_add (l : Observers) (p q : ℝ[X]) (t : ℝ) :
    observe l (p+C t*q) = (observe l p).combine (observe l q) 1 t := by
  simp only [observe,FullTrace.combine,← smul_eq_C_mul,map_add,map_smul,smul_eq_mul,one_mul]

theorem Scans.eq (h : Scans P D l) (hp : p-q ∈ D.v) : observe l p = observe l q := by
  have he (i : Channel) : l i p = l i q := by
    have hh := h.old i hp
    rwa [map_sub,sub_eq_zero] at hh
  simp only [observe,he]

theorem Scans.unique_mark (h : Scans P D l)
    (ht : DistinctReadings (observingGauge P D l) (observe l p) (observe l q))
    (hp : oneProduct D.v p) {t : ℝ} (hm : oneProduct D.v (p+C t*q)) : t=0 := by
  apply ht.finite (h.pass hp)
  rw [← observe_add]
  exact h.pass hm

end
end StructureCompetition.PencilSelection
