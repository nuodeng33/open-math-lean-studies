import DriftWitness

noncomputable section
namespace MovingPole
open PowerSeries IsLocalRing Matrix
open scoped Polynomial
attribute [local instance] jetLocal jetComplete
variable {K : Type*} [Field K] {n k h : ℕ}

def columns (K : Type*) [Field K] (h : ℕ) (hkn : k ≤ n) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (J K n)⟦X⟧) (v : ι → (J K n)⟦X⟧) (i : ι), Parallel M v i →
      (v i).map (residue (J K n)) ≠ 0 → central (v i) = h →
         (v i).map (cut K hkn) ∣ ((M *ᵥ v) i).map (cut K hkn)

def quadratics (K : Type*) [Field K] (h : ℕ) (hkn : k ≤ n) : Prop :=
  ∀ p q : (J K n)⟦X⟧, Relation 2 p q → q.map (residue (J K n)) ≠ 0 →
    central q = h → q.map (cut K hkn) ∣ p.map (cut K hkn)

theorem exactThreshold (K : Type*) [Field K] (h : ℕ) (hkn : k ≤ n) :
    (columns K h hkn ↔ k*(h+1) ≤ n) ∧
    (quadratics K h hkn ↔ k*(h+1) ≤ n) := by
  by_cases e : k*(h+1) ≤ n
  · refine ⟨iff_of_true ?_ e,iff_of_true ?_ e⟩
    · intro ι _ _ M v i h1 h2 h3
      exact vectorInitial h1 h2 (k:=k) (by rw [h3];exact e)
    · intro p q h1 h2 h3
      exact initialSegment h2 h1 (k:=k) (by simpa [h3] using e)
  · obtain ⟨M,v,ha,hb,hc,hd,he⟩ := escape hkn (lt_of_not_ge e) K
    exact ⟨iff_of_false (fun hc' => he (hc' (Fin 2) M v 1 ha hb hc)) e,
      iff_of_false (fun hq => he (hq _ _ hd hb hc)) e⟩

theorem fromEigenvalue {B : Type*} [CommRing B] {φ : (J K n)⟦X⟧ →+* B}
    {p q : (J K n)⟦X⟧} {z : B} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (J K n)⟦X⟧} {v : ι → B} {i : ι}
    (hi : Function.Injective φ) (he : φ p = φ q * z)
    (hv : M.map φ *ᵥ v = z • v) (hi' : v i ∈ nonZeroDivisors B)
    (hg : q.map (residue (J K n)) ≠ 0)
    (hk : k*(central q * (Fintype.card ι-1)+1) ≤ n) :
    q.map (cut K (show k ≤ n from le_trans (Nat.le_mul_of_pos_right k (by omega)) hk)) ∣
      p.map (cut K (show k ≤ n from le_trans (Nat.le_mul_of_pos_right k (by omega)) hk)) :=
  initialSegment hg (eigenRelation hi he hv hi') hk

end MovingPole
