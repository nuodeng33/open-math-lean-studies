module

public import TenB.Cube

/-! Ten disjoint parameter slabs give ten genuine ordered solutions even before
intersecting with the rational regular open. -/
@[expose] public section
namespace MultiplicationBudget.TenB
open OrderedB BBoxes MatrixCertificates.Dyadic Cubic32
open ReflectionB
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 48000

lemma slabs {a b : ℤ} (h : 2*radius < |a-b|) :
    2*scaled radius < |scaled a-scaled b| := by
  rw [←scale_sub,scaled,scaled,abs_div,abs_of_pos I.scale_pos,←mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right I.scale_pos).mpr (by exact_mod_cast h)

lemma distinct {a b : ℤ} (h : 2*radius < |a-b|) {x : ℝ}
    (ha : |x-scaled a| ≤ scaled radius) (hb : |x-scaled b| ≤ scaled radius) : False := by
  have he := abs_sub_le (scaled a) x (scaled b)
  rw [abs_sub_comm _ x] at he
  linarith only [slabs h,ha,hb,he]

theorem ten (z : Five) (hz : ∀ i, Reaches (z i)) (hs : Separated z)
    {y : Slots ℝ} (hy : Near y) :
    ∃ f : Idx → Fiber y, Function.Injective f ∧
      ∀ i, |(f i).val 2 - scaled (marker z i)| ≤ scaled radius := by
  choose a ha hb using attain z hz hy
  refine ⟨fun i => ⟨a i,ha i⟩,?_,hb⟩
  intro i j he
  have eq : a i = a j := congrArg Subtype.val he
  by_contra ne
  exact distinct (hs i j ne) (hb i) (by rw [eq];exact hb j)

lemma size_idx : Nat.card Idx = 10 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]

lemma lower_real {y : Slots ℝ} (h : Ordinary y)
    {f : Idx → Fiber y} (hf : Function.Injective f) : 10 ≤ Nat.card (Fiber y) := by
  let _ := h.real_finite
  rw [←size_idx]
  exact Nat.card_le_card_of_injective f hf

lemma compare_complex {y : Slots ℝ} (h : Ordinary y) : Nat.card (Fiber y) ≤ N := by
  let _ := h.finite
  let g := fun t : Fiber y => (descend y t).val
  have hi : Function.Injective g :=
    Subtype.val_injective.comp (descent_bijective y).1
  rw [←h.count]
  exact Nat.card_le_card_of_injective g hi

theorem open_ten (z : Five) (hz : ∀ i, Reaches (z i)) (hs : Separated z) :
    ∃ U : Set (Slots ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, Near y ∧ Ordinary y ∧ 10 ≤ Nat.card (Fiber y) := by
  obtain ⟨p,_,ho,hd,h⟩ := ordinary_generic
  let B := Metric.ball TenB.base (scaled eta)
  have hB : B.Nonempty := ⟨_,Metric.mem_ball_self eta_pos⟩
  have bo : IsOpen B := Metric.isOpen_ball
  refine ⟨B ∩ {y | MvPolynomial.aeval y p ≠ 0},bo.inter ho,?_,?_⟩
  · exact dense_iff_inter_open.mp hd B bo hB
  intro y hy
  have hn := near_ball hy.1
  have r := h y hy.2
  obtain ⟨_,hf,_⟩ := ten z hz hs hn
  exact ⟨hn,r,lower_real r hf⟩

theorem lower_degree (z : Five) (hz : ∀ i, Reaches (z i)) (hs : Separated z) :
    10 ≤ N := by
  obtain ⟨U,_,⟨y,hy⟩,h⟩ := open_ten z hz hs
  obtain ⟨_,ho,hn⟩ := h y hy
  exact hn.trans (compare_complex ho)

end
end MultiplicationBudget.TenB
