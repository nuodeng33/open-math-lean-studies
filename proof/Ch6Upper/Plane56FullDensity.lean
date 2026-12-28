module
public import Ch6Upper.Plane56AxisAccess
public import Ch6Upper.Plane56JointValue
public import Ch6Upper.TypicalCostActual

@[expose] public section

/-! Identify the full Euclidean error with the exact-degree density
test on the original relative target space. Include gate padding. -/
namespace Ch6Upper.Plane56.ThinError
open Polynomial Set Metric Filter Topology MultiplicationBudget.DropUnion
open StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open MF25.ChapterSix.UpperComplete MF25.ChapterSix.RealHistory
open MultiplicationBudget.AlgebraicBoundary
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000

def attainable (m d : ℕ) : Set (VectorAt d) :=
  {x | (make x).coeff d ≠ 0 ∧ Output initial m (make x)}

theorem exact_at_budget (m d : ℕ) :
    attainable m d = exactOutputs m d := by
  ext x
  have eq : (make x).coeff d = x (Fin.last d) := make_get x (Fin.last d)
  constructor
  · rintro ⟨hn,h⟩
    have hd : (make x).natDegree = d :=
      natDegree_eq_of_le_of_coeff_ne_zero (make_height x) hn
    exact ⟨eq.symm.trans_ne hn,make x,m,le_rfl,Axis.initial_iff.mpr h,hd,
      fun i => (make_get x i).symm⟩
  · rintro ⟨hn,p,k,hk,hp,hd,hr⟩
    have me : make x = p := by
      have hv : x = coordinates (d+1) p := funext hr
      rw [hv]
      exact make_inv (by omega)
    refine ⟨eq.trans_ne hn,?_⟩
    rw [me]
    obtain ⟨V,hV,hq⟩ := Axis.initial_iff.mp hp
    have pad : ∀ j, k ≤ j → Program initial j V := by
      intro j hj
      induction hj with
      | refl => exact hV
      | step _ ih => exact program_pad ih
    exact ⟨V,pad m hk,hq⟩

theorem in_completed {d : ℕ} {S : Set (VectorAt d)} (x : AvoidEucl (d+1)) :
    x ∈ completed S ↔ avoidDecode x ∈ closure S := by
  have hd : LipschitzWith 1 (avoidDecode (n:=d+1)) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      simpa only [NNReal.coe_one,one_mul] using avoid_decode_dist u v
  have he : Continuous (avoidEncode (n:=d+1)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => ℝ)
  have fd : MapsTo avoidDecode (lift S) S := fun _ hy => hy
  have fe : MapsTo avoidEncode S (lift S) := fun _ hy => hy
  exact ⟨fun h => fd.closure hd.continuous h, fun h => fe.closure he h⟩

theorem dense_iff_complete (m d : ℕ) :
    DenseAt m d ↔ ∀ x, x ∈ completed (attainable m d) := by
  constructor
  · intro hd x
    have hm : ∀ y : AvoidEucl (d+1), y (Fin.last d) ≠ 0 → y ∈ completed (attainable m d) := by
      intro y hy
      rw [in_completed,exact_at_budget]
      exact hd (avoidDecode y) hy
    by_cases hz : x (Fin.last d) = 0
    · let f (t : ℝ) : AvoidEucl (d+1) := x + t • PiLp.single 2 (Fin.last d) 1
      have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
      have ht : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 x) := by
        have h := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
        simpa only [f,zero_smul,add_zero] using h
      apply isClosed_closure.mem_of_tendsto ht
      have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
      filter_upwards [hn] with t h
      apply hm
      simpa only [f,PiLp.add_apply,PiLp.smul_apply,PiLp.single_eq_same,hz,zero_add,
        smul_eq_mul,mul_one] using h
    · exact hm _ hz
  · intro h v _
    have w := (in_completed (S:=attainable m d) (avoidEncode v)).mp (h (avoidEncode v))
    rw [exact_at_budget] at w
    exact w

theorem error_zero {m d : ℕ} (ne : (attainable m d).Nonempty) (hs : stable (attainable m d)) :
    peak (completed (attainable m d)) = 0 ↔ DenseAt m d := by
  rw [dense_iff_complete]
  let K := completed (attainable m d)
  obtain ⟨x,_,he,hu⟩ := peak_attained K
  constructor
  · intro h y
    have b := avoid_cone_bound K (origin ne hs) (stable_closed hs) isClosed_closure _ hu y
    change peak K = 0 at h
    rw [h,mul_zero] at b
    have hc : IsClosed K := isClosed_closure
    exact (hc.mem_iff_infDist_zero ⟨0,origin ne hs⟩).mpr (b.antisymm infDist_nonneg)
  · intro hall
    exact he.symm.trans (infDist_zero_of_mem (hall x))

theorem gap_positive {m d : ℕ} (ne : (attainable m d).Nonempty) (hs : stable (attainable m d)) :
    0 < peak (completed (attainable m d)) ↔ (TypicalCost.H m d).Nonempty := by
  have z := error_zero ne hs
  rw [←TypicalCost.dense_iff_ambient] at z
  constructor
  · intro hp
    by_contra hm
    have den : Dense (TypicalCost.E m d) := fun y => by
      by_contra h
      exact hm ⟨y,h⟩
    exact hp.ne' (z.mpr den)
  · rintro ⟨y,hy⟩
    exact (peak_nonneg _).lt_of_ne (fun e => hy (z.mp e.symm y))

theorem seven_gap : 0 < sevenError ↔ (TypicalCost.H 7 44).Nonempty :=
  gap_positive (m:=7) (d:=44) seven_nonempty seven_stable

theorem eight_gap : 0 < allError ↔ (TypicalCost.H 8 56).Nonempty :=
  gap_positive (m:=8) (d:=56) (listed_nonempty.mono listed32_subset_full) full_stable

#print axioms exact_at_budget
#print axioms dense_iff_complete
#print axioms error_zero
#print axioms seven_gap
#print axioms eight_gap
end
end Ch6Upper.Plane56.ThinError
