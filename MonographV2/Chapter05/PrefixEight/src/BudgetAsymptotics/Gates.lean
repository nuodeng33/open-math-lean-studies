module

public import MatrixCertificates.MultiplicationScaling

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Circuit
open Polynomial
noncomputable section

variable {K R : Type*} [Field K] [CommRing R]

abbrev Register (R : Type*) [CommRing R] := Submodule R R[X]
def start (R : Type*) [CommRing R] : Register R := Submodule.span R {1,X}

def adjoin (V : Register R) (p : R[X]) := V ⊔ Submodule.span R {p}

lemma old_mem {V : Register R} {p f : R[X]} (hf : f ∈ V) : f ∈ adjoin V p :=
  Submodule.mem_sup_left hf

lemma new_mem (V : Register R) (p : R[X]) : p ∈ adjoin V p :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

lemma split_mem {V : Register R} {p f : R[X]} (hf : f ∈ adjoin V p) :
    ∃ g ∈ V, ∃ c : R, f = g + c • p := by
  obtain ⟨g,hg,w,hw,e⟩ := Submodule.mem_sup.mp hf
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨g,hg,c,e.symm⟩

/-- The original multiplication model with an explicit cap on the raw products. -/
inductive Capped (r : ℕ) : Space K → ℕ → K[X] → Prop where
  | finish {V p} (hp : p ∈ V) : Capped r V 0 p
  | gate {V n p f g} (hf : f ∈ V) (hg : g ∈ V) (cap : (f*g).natDegree ≤ r)
      (rest : Capped r (adjoin V (f*g)) n p) : Capped r V (n+1) p

theorem Capped.computes {r n : ℕ} {V : Space K} {p : K[X]} (h : Capped r V n p) :
    Computes V n p := by
  induction h with
  | finish hp => exact .finish hp
  | gate hf hg _ _ ih => exact .gate hf hg ih

theorem Capped.smul {r n : ℕ} {V : Space K} {p : K[X]} (h : Capped r V n p) (c : K) :
    Capped r V n (c • p) := by
  induction h with
  | finish hp => exact .finish (Submodule.smul_mem _ _ hp)
  | gate hf hg hc _ ih => exact .gate hf hg hc ih

/-- The intervening polynomial at every value of ε, including ε = 0. -/
def corrected (ε : R) (A D F G : R[X]) := A * F + D * G + ε • (F * G)

lemma correction_identity (ε : R) (A D F G : R[X]) :
    (A + ε • G) * (D + ε • F) = A * D + ε • corrected ε A D F G := by
  simp only [corrected,smul_eq_C_mul]
  ring

lemma correction_mem {V : Space K} {ε : K} (he : ε ≠ 0)
    {A D F G : K[X]} (had : A*D ∈ V) :
    corrected ε A D F G ∈ adjoin V ((A + ε • G) * (D + ε • F)) := by
  let W := adjoin V ((A + ε • G) * (D + ε • F))
  have hp : A * D + ε • corrected ε A D F G ∈ W := by
    rw [← correction_identity]
    exact new_mem _ _
  have h := W.smul_mem ε⁻¹ (W.sub_mem hp (old_mem had))
  rwa [add_sub_cancel_left,inv_smul_smul₀ he] at h

/-- Limit expressions are allowed here. The availability of A*D is
checked explicitly, as is the degree of the raw product before subtraction. -/
inductive Schedule (r : ℕ) (ε : R) : Register R → ℕ → R[X] → Prop where
  | finish {V p} (hp : p ∈ V) : Schedule r ε V 0 p
  | gate {V n p f g} (hf : f ∈ V) (hg : g ∈ V) (cap : (f*g).natDegree ≤ r)
      (rest : Schedule r ε (adjoin V (f*g)) n p) : Schedule r ε V (n+1) p
  | step {V n p A D F G} (ha : A ∈ V) (hd : D ∈ V) (had : A*D ∈ V)
      (hf : F ∈ V) (hg : G ∈ V) (cap : ((A + ε • G)*(D + ε • F)).natDegree ≤ r)
      (rest : Schedule r ε (adjoin V (corrected ε A D F G)) n p) :
      Schedule r ε V (n+1) p

def Preserves (φ : R →+* K) (V : Register R) (W : Space K) : Prop :=
  ∀ p ∈ V, p.map φ ∈ W

lemma preserves_start (φ : R →+* K) : Preserves φ (start R) (inputs K) := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    apply Submodule.subset_span
    rcases hp with rfl|rfl <;> simp
  | zero => simp
  | add _ _ _ _ ih ig => rw [Polynomial.map_add]; exact Submodule.add_mem _ ih ig
  | smul c _ _ ih => rw [Polynomial.map_smul]; exact Submodule.smul_mem _ (φ c) ih

lemma Preserves.adjoin_step {φ : R →+* K} {V : Register R} {W : Space K}
    (h : Preserves φ V W) {p : R[X]} {q : K[X]} (hp : p.map φ ∈ adjoin W q) :
    Preserves φ (adjoin V p) (adjoin W q) := by
  intro f hf
  obtain ⟨g,hg,c,rfl⟩ := split_mem hf
  rw [Polynomial.map_add,Polynomial.map_smul]
  exact Submodule.add_mem _ (old_mem (h g hg)) (Submodule.smul_mem _ _ hp)

theorem Schedule.specialize {r n : ℕ} {ε : R} {p : R[X]} {V : Register R}
    (h : Schedule r ε V n p) (φ : R →+* K) (he : φ ε ≠ 0)
    {W : Space K} (hw : Preserves φ V W) : Capped r W n (p.map φ) := by
  induction h generalizing W with
  | finish hp => exact .finish (hw _ hp)
  | gate hf hg hc _ ih =>
    refine .gate (hw _ hf) (hw _ hg) ?_ (ih (hw.adjoin_step ?_))
    · rw [←Polynomial.map_mul]
      exact natDegree_map_le.trans hc
    · rw [Polynomial.map_mul]
      exact new_mem _ _
  | step ha hd had hf hg hc _ ih =>
    refine .gate (hw _ (Submodule.add_mem _ ha (Submodule.smul_mem _ ε hg)))
      (hw _ (Submodule.add_mem _ hd (Submodule.smul_mem _ ε hf))) ?_ (ih (hw.adjoin_step ?_))
    · rw [←Polynomial.map_mul]
      exact natDegree_map_le.trans hc
    · simp only [corrected,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_smul]
      exact correction_mem he (by rw [←Polynomial.map_mul]; exact hw _ had)

end
end MultiplicationBudget.BudgetAsymptotics.Circuit
