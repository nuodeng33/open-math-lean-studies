import MatchGateStep

namespace MatchGate
universe u
variable {ι : Type*} {K R : Type u} [Field K] [CharZero K] [CommRing R]
    [Algebra K R] [Fintype ι]

def Achieve (A : ι → R) (φ : R) (I : Ideal R) (m : ℕ) (T : List (ι → K)) : Prop :=
  ∃ r : ι → R, (∀ i,r i-1 ∈ I^(m+1)) ∧ (∑ i,r i*A i) = 0 ∧
    SqMod (φ*∏ i,r i) (batch T (fun i => r i*A i))

theorem combine {J : Ideal R} {a b : R} (ha : a-1 ∈ J) (hb : b-1 ∈ J) :
    a*b-1 ∈ J := by
  convert J.add_mem (J.mul_mem_right b ha) hb using 1
  ring

theorem insert_row {A : ι → R} {I : Ideal R}
    (hi : I ≤ Ring.jacobson R) (ha : Ideal.span (Set.range A) = I)
    {φ : R} (hφ : φ-1 ∈ I) {m : ℕ} {T : List (ι → K)}
    (ht : Achieve A φ I m T) {l : ι → K} (hl : Gate Finset.univ l) :
    Achieve A φ I m (l::T) := by
  obtain ⟨r,hr,hz,hs⟩ := ht
  let X := fun i => r i*A i
  have htI : I^(m+1) ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero _)
  have hu (i) := unit_cut hi (htI (hr i))
  have hx : Ideal.span (Set.range X) = I :=
    (span_units (x:=A) (y:=X) (fun i => ⟨_,hu i,rfl⟩)).symm.trans ha
  have hm (i) : X i ∈ I := by rw [← hx]; exact Ideal.subset_span ⟨i,rfl⟩
  have hp := combine hφ (htI (product_one hr Finset.univ))
  obtain ⟨p,hs',hz',hφ'⟩ := one_step hi hx hz hp (batch_mem hm T) hs hl m
  have hb : principal (batch T (fun i => p i*X i)) = principal (batch T X) := by
    apply batch_preserved hi
    intro i
    rw [← sub_one_mul]
    exact (principal (batch T X)*I).mul_mem_right _ (Ideal.mul_mono_right htI (hs' i))
  refine ⟨fun i => p i * r i,fun i => combine (Ideal.mul_le_right (hs' i)) (hr i),?_,?_⟩
  · simp only [mul_assoc]
    exact hz'
  · obtain ⟨s,hsu,hq⟩ := hφ'
    refine ⟨s,hsu,?_⟩
    have pp (a b : R) : principal (a*b) = principal a*principal b :=
      (Ideal.span_singleton_mul_span_singleton a b).symm
    rw [pp] at hq
    rw [batch,pp,Finset.prod_mul_distrib,mul_comm (∏ i,p i),← mul_assoc]
    simp only [mul_assoc (p _) (r _) (A _)]
    rw [← hb] at hq
    exact hq

theorem batch_rows {A : ι → R} {I : Ideal R}
    (hi : I ≤ Ring.jacobson R) (ha : Ideal.span (Set.range A) = I)
    (hz : ∑ i,A i = 0) {φ : R} (hφ : φ-1 ∈ I) (m : ℕ)
    {T : List (ι → K)} (ht : ∀ l ∈ T,Gate Finset.univ l) :
    Achieve A φ I m T := by
  induction T with
  | nil =>
    refine ⟨fun _ => 1,fun _ => by simp,by simpa using hz,1,isUnit_one,?_⟩
    rw [batch,principal,Ideal.span_singleton_one]
    exact Submodule.mem_top
  | cons l T ih =>
    exact insert_row hi ha hφ (ih (fun a h => ht a (List.mem_cons_of_mem _ h)))
      (ht l (List.mem_cons_self ..))

end MatchGate
