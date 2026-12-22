module

public import Extensions.Chart34

/-! At all parameter vectors the degree-32 coordinate is exactly the last readout weight. -/

@[expose] public section

namespace MultiplicationBudget.Chart.Exact34
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


private structure Top (d : ℕ) (p : ℝ[X]) : Prop where
  monic : p.Monic
  deg : p.natDegree=d

private theorem Top.term {a b : ℕ} {p q : ℝ[X]} (hp : Top a p) (hq : Top b q)
    (lt : b<a) (c : ℝ) : Top a (p+C c*q) := by
  have hd := (natDegree_C_mul_le c q).trans_lt (hq.deg.trans_lt (lt.trans_eq hp.deg.symm))
  exact ⟨hp.monic.add_of_left (degree_lt_degree hd),
    (natDegree_add_eq_left_of_natDegree_lt hd).trans hp.deg⟩

private theorem Top.product {a b : ℕ} {p q : ℝ[X]} (hp : Top a p) (hq : Top b q) :
    Top (a+b) (p*q) :=
  ⟨hp.monic.mul hq.monic,by rw [natDegree_mul hp.monic.ne_zero hq.monic.ne_zero,hp.deg,hq.deg]⟩

private def Low (p : ℝ[X]) : Prop := p.natDegree ≤ 20

private theorem Low.term {p q : ℝ[X]} {b : ℕ} (hp : Low p) (hq : Top b q) (le : b≤20)
    (c : ℝ) : Low (p+C c*q) :=
  (natDegree_add_le ..).trans (max_le hp ((natDegree_C_mul_le ..).trans (hq.deg.trans_le le)))

theorem leading_readout (w : Fin 34 → ℝ) :
    (circuit (fun k => C (w k)) (X:ℝ[X])).coeff 32 = w 33 := by
  let a : ℝ[X] := X*X
  let b := (a+C (w 0)*X)*a
  let c := (b+C (w 1)*X+C (w 2)*a)*(b+C (w 3)*X+C (w 4)*a)
  let d := (c+C (w 5)*X+C (w 6)*a+C (w 7)*b)*(b+C (w 8)*X+C (w 9)*a)
  let e := (d+C (w 10)*X+C (w 11)*a+C (w 12)*b+C (w 13)*c)*
    (c+C (w 14)*X+C (w 15)*a+C (w 16)*b)
  let f := (e+C (w 17)*X+C (w 18)*a+C (w 19)*b+C (w 20)*c+C (w 21)*d)*
    (d+C (w 22)*X+C (w 23)*a+C (w 24)*b+C (w 25)*c)
  let z := C (w 26)+C (w 27)*X+C (w 28)*a+C (w 29)*b+C (w 30)*c+C (w 31)*d+C (w 32)*e
  have hx : Top 1 X := ⟨monic_X,natDegree_X⟩
  have ha : Top 2 a := hx.product hx
  have hb : Top 4 b := (ha.term hx (by decide) _).product ha
  have hc : Top 8 c := ((hb.term hx (by decide) _).term ha (by decide) _).product
    ((hb.term hx (by decide) _).term ha (by decide) _)
  have hd : Top 12 d := (((hc.term hx (by decide) _).term ha (by decide) _).term hb
    (by decide) _).product ((hb.term hx (by decide) _).term ha (by decide) _)
  have he : Top 20 e := ((((hd.term hx (by decide) _).term ha (by decide) _).term hb
    (by decide) _).term hc (by decide) _).product
    (((hc.term hx (by decide) _).term ha (by decide) _).term hb (by decide) _)
  have hf : Top 32 f := (((((he.term hx (by decide) _).term ha (by decide) _).term hb
    (by decide) _).term hc (by decide) _).term hd (by decide) _).product
    ((((hd.term hx (by decide) _).term ha (by decide) _).term hb (by decide) _).term hc
      (by decide) _)
  have h₀ : Low (C (w 26)) := (natDegree_C _).trans_le (by decide)
  have hz : Low z := ((((((h₀.term hx (by decide) _).term ha (by decide) _).term hb
    (by decide) _).term hc (by decide) _).term hd (by decide) _).term he (by decide) _)
  have ht : f.coeff 32=1 := hf.deg ▸ hf.monic.coeff_natDegree
  change (z+C (w 33)*f).coeff 32 = _
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (show z.natDegree < 32 from
    Nat.lt_of_le_of_lt hz (by decide)),coeff_C_mul,ht,mul_one,zero_add]

theorem poly34_eq (v : R33) :
    poly34 v = circuit (fun k => C (param34 v k)) (X:ℝ[X]) := by
  have eq : (fun i => C (embed34 (param34 v) i)) = embed34 (fun i => C (param34 v i)) := by
    funext i
    fin_cases i <;> first | rfl | exact map_zero _
  rw [poly34,embedded_circuit,eq]

theorem leading_coordinate (v : R33) : coeff34 v (Fin.last 32) = param34 v 33 := by
  change (poly34 v).coeff 32 = _
  rw [poly34_eq,leading_readout]

end MultiplicationBudget.Chart.Exact34
