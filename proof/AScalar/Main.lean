module

public import AScalar.Wire

/-! MEAN-PAIR. Including lower-degree readouts in the raw square16 image does not change its Euclidean closure. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


open Filter Set Topology Metric

def rawImage := Set.range (fun v => coeffs 32 (wire v))

lemma outputs_raw : outputs ⊆ rawImage := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨_,v,_,rfl⟩ := path_iff_wire.mp hp
  exact ⟨v,rfl⟩

lemma Wiring.read (x : Wiring) : x.value ∈ x.head.rows :=
  x.head.all.insert (const_mem x.head.all.one _) le_rfl x.out

lemma Wiring.actual (x : Wiring) (h : p ∈ x.head.rows) (hd : p.natDegree = 32) : Path p := by
  let y := low16 x.x x.l x.r x.u x.v x.s x.t
  exact ⟨hd,_,_,_,x.head.rows,low8_grow x.x x.l x.r,low12_via _ _ _ x.u x.v,
    low16_via _ _ _ _ _ x.s x.t,y.via y le_rfl x.j x.i,h⟩

lemma Wiring.mem (x : Wiring) : coeffs 32 x.value ∈ KA := by
  let q := x.head.P
  have h : Tendsto (fun t => coeffs 32 (move x.value q t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (coeffs 32 x.value)) :=
    ((asEuclidean 32).continuous.tendsto _).comp (move_limit x.value q 32)
  apply isClosed_closure.mem_of_tendsto h
  filter_upwards [remove_one (x.value.coeff 32)] with t ht
  have hm : move x.value q t ∈ x.head.rows :=
    x.head.rows.add_mem x.read (x.head.rows.smul_mem t (newRow _ _))
  have hd : (move x.value q t).natDegree = 32 := by
    refine le_antisymm (x.head.cap _ hm) (le_of_not_gt ?_)
    intro hi
    have he := coeff_eq_zero_of_natDegree_lt hi
    rw [move_coeff,show q.coeff 32 = 1 from x.head.high.coeff,mul_one] at he
    exact ht he
  exact subset_closure ⟨_,x.actual hm hd,rfl⟩

theorem closure_wire : closure rawImage = KA := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono outputs_raw)
  rintro _ ⟨v,rfl⟩
  change coeffs 32 (wire v) ∈ KA
  rw [wire_parse]
  exact (parse v).mem

theorem wire_distance (y : Coeff 32) :
    infDist y (closure rawImage) = ⨅ z : Candidate, score y z := by
  rw [closure_wire]
  exact distance_formula y

end
end MultiplicationBudget.AScalar
