import SevenEqualityForce
import StructureCompetition.SevenMarks.Finite
import StructureCompetition.SevenMarks.Count

/-! Seven distinct projective positions spend all available degrees in both octic tests. -/
namespace StructureCompetition.SevenMarks
open Polynomial Chapter10.SevenEquality
open scoped Polynomial
noncomputable section
open Classical
set_option maxHeartbeats 1600000

variable {y : Curve}

theorem Curve.finite_of_seven_usable (h : y.valid)
    (hu : 7 ≤ (Prod.fst '' y.usable).ncard) :
    y.positions.Finite ∧ 7 ≤ y.positions.ncard := by
  have hf := Curve.usable_finite h
  have ni : ¬ y.identical := by
    intro hi
    have lo := hu.trans (Set.ncard_image_le (f:=Prod.fst) hf)
    rw [Set.ncard_eq_toFinset_card _ hf] at lo
    have hi' := Curve.five_identical (S:=hf.toFinset) h hi
      (by rw [Set.Finite.coe_toFinset])
    omega
  have fin : y.positions.Finite := by
    by_cases ha : y.rA = 0
    · by_cases hb : y.rB = 0
      · have hn : y.c₆ ≠ 0 := fun hc => ni ⟨ha,hb,hc⟩
        exact (Curve.degree_bound h hn).1
      exact (Curve.count_test (n:=6) hb (fun _ ht => (Curve.test_roots h ht).2.1)
        (Curve.degrees h).2.1 (fun hi => (Curve.smaller h hi).2.1)).1
    exact (Curve.count_test (n:=6) ha (fun _ ht => (Curve.test_roots h ht).1)
      (Curve.degrees h).1 (fun hi => (Curve.smaller h hi).1)).1
  have inc : Prod.fst '' y.usable ⊆ y.positions := by
    rw [← y.projection]
    exact Set.image_mono (fun _ h => h.1)
  exact ⟨fin,hu.trans (Set.ncard_le_ncard inc fin)⟩

theorem Curve.what_equality_forces (h : y.valid)
    (extreme : (y.positions.Finite ∧ 7 ≤ y.positions.ncard) ∨
      7 ≤ (Prod.fst '' y.usable).ncard) :
    y.positions.Finite ∧ y.positions.ncard = 7 ∧ y.c₆ = 0 ∧
    y.rA ≠ 0 ∧ y.rB ≠ 0 ∧ ¬ y.row 0 ∣ y.d ∧
    y.rA.natDegree = (if y.infinite then 6 else 7) ∧
    y.rB.natDegree = (if y.infinite then 6 else 7) ∧
    (∀ t, y.marked t → 0 < y.atRow t 0 ∧ y.atRow t 1 ≠ 0 ∧ y.atRow t 2 ≠ 0 ∧
      eval t (derivative y.rA) ≠ 0 ∧ eval t (derivative y.rB) ≠ 0) ∧
    ∃ k : ℝ, k ≠ 0 ∧ y.row 2=C k*y.row 1 ∧ y.g=C k*y.f ∧
      y.axes.2.1=k*y.axes.1 ∧ y.row 4=C k*y.row 3 ∧ y.rB=C k^2*y.rA := by
  obtain ⟨fin,seven⟩ := extreme.elim id (Curve.finite_of_seven_usable h)
  obtain ⟨count,cross,nz⟩ := Curve.at_seven h fin seven
  let s := (Curve.missing fin).toFinset
  have mem (t : ℝ) : t ∈ s ↔ y.marked t := (Curve.missing fin).mem_toFinset
  have hc := (Curve.count_finset (y:=y) s (fun t ht => (mem t).mpr ht)).2
  have bounds : y.rA.natDegree ≤ s.card ∧ y.rB.natDegree ≤ s.card ∧
      (if y.infinite then 6 else 7 : ℕ) ≤ s.card := by
    by_cases hi : y.infinite
    · rw [ite_eq_left hi] at hc ⊢
      obtain ⟨ha,hb,_⟩ := Curve.smaller h hi
      omega
    rw [ite_eq_right hi] at hc ⊢
    obtain ⟨ha,hb,_⟩ := Curve.degrees h
    omega
  have ne : s.Nonempty := Finset.card_pos.mp (by
    have b := bounds.2.2
    split at b <;> omega)
  have ht : OnList s y.rA :=
    ⟨bounds.1,fun t h' => (Curve.test_roots h ((mem t).mp h')).1⟩
  have hu : OnList s y.rB :=
    ⟨bounds.2.1,fun t h' => (Curve.test_roots h ((mem t).mp h')).2.1⟩
  have ctrl : y.row 0 ∣ y.row 1*y.row 2 → y.row 0 ∣ y.d := by
    intro hab
    unfold Curve.d
    exact dvd_mul_of_dvd_right
      (dvd_sub hab (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)) _
  have zero (t : ℝ) (hs : t ∈ s) (hz : eval t (y.row 0) = 0) :
      eval t (y.row 1) = 0 ∧ eval t (y.row 2) = 0 := by
    obtain ⟨z,hz'⟩ := (mem t).mp hs
    rw [y.evaluate] at hz
    rw [y.evaluate,y.evaluate]
    obtain ⟨ha,hb,_⟩ := four_of_zero h.1 hz hz'
    exact ⟨ha,hb⟩
  have eq : y.row 1*y.g = y.row 2*y.f := sub_eq_zero.mp cross
  obtain ⟨nd,na,nb,points,k⟩ :=
    pin (p:=y.row 0) (a:=y.row 1) (b:=y.row 2) (c:=y.row 3) (e:=y.row 4)
      (f:=y.f) (g:=y.g) (d:=y.d) (u:=y.axes.1) (v:=y.axes.2.1)
      ht hu nz eq ne (Curve.monic h).2 rfl rfl ctrl zero
  have da := root_count na ht.root
  have db := root_count nb hu.root
  refine ⟨fin,count,cross,na,nb,nd,?_,?_,?_,k⟩
  · apply le_antisymm _ (bounds.2.2.trans da)
    split
    · next hi => exact (Curve.smaller h hi).1
    · exact (Curve.degrees h).1
  · apply le_antisymm _ (bounds.2.2.trans db)
    split
    · next hi => exact (Curve.smaller h hi).2.1
    · exact (Curve.degrees h).2.1
  intro t hm
  obtain ⟨hp,ha,hb,h₁,h₂⟩ := points t ((mem t).mpr hm)
  rw [y.evaluate] at hp ha hb
  obtain ⟨z,hz⟩ := hm
  have nonneg : 0 ≤ y.atRow t 0 := by rw [(square_first hz).1]; exact sq_nonneg _
  exact ⟨lt_of_le_of_ne nonneg hp.symm,ha,hb,h₁,h₂⟩

#print axioms Curve.finite_of_seven_usable
#print axioms Curve.what_equality_forces
end
end StructureCompetition.SevenMarks
