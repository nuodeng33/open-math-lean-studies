module
public import HitChernoff
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
open scoped Classical
variable {n m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
noncomputable section
def maskFiber (H : Finset Ω) (I : Finset (Fin n)) :=
  univ.filter (fun X : Fin n→Ω => hitMask H X=I)
theorem fiber_mem_iff {H : Finset Ω} {I : Finset (Fin n)} (X : maskFiber H I) (j:Fin n) :
    X.val j∈H ↔ j∈I := by
  have h := (mem_filter.mp X.property).2
  change hitMask H X.val=I at h
  calc
    _ ↔ j∈hitMask H X.val := by simp [hitMask]
    _ ↔ j∈I := Iff.of_eq (congrArg (fun Q : Finset (Fin n)=>j∈Q) h)

/-- The exact uniform conditional product on each hit-mask (including empty fibers). -/
def fiberEquiv (H : Finset Ω) (I : Finset (Fin n)) :
    maskFiber H I ≃ (I → H) × ({j:Fin n // j∉I} → (Hᶜ : Finset Ω)) where
  toFun X := ⟨fun j=>⟨X.val j,(fiber_mem_iff X j).mpr j.property⟩,
    fun j=>⟨X.val j,Finset.mem_compl.mpr (fun hj=>j.property ((fiber_mem_iff X j).mp hj))⟩⟩
  invFun p := ⟨fun j=>if h:j∈I then (p.1 ⟨j,h⟩).val else (p.2 ⟨j,h⟩).val,by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    ext j
    simp only [hitMask,mem_filter,mem_univ,true_and]
    split_ifs with h
    · exact iff_of_true (p.1 ⟨j,h⟩).property h
    · exact iff_of_false (mem_compl.mp (p.2 ⟨j,h⟩).property) h⟩
  left_inv X := by apply Subtype.ext;funext j;dsimp;split <;> rfl
  right_inv p := by
    apply Prod.ext <;> funext j <;> apply Subtype.ext
    · simp [j.property]
    · simp [j.property]

def pickSlots (I : Finset (Fin n)) (hI : m≤I.card) : Fin m ⊕ Fin (I.card-m) ≃ I :=
  finSumFinEquiv.trans ((finCongr (Nat.add_sub_of_le hI)).trans I.equivFin.symm)

def splitHits (I : Finset (Fin n)) (hI : m≤I.card) (H : Finset Ω) :
    (I→H) ≃ (Fin m → H) × (Fin (I.card-m) →H) :=
  ((pickSlots I hI).symm.arrowCongr (Equiv.refl H)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def firstHitsEquiv (I : Finset (Fin n)) (hI : m≤I.card) (H : Finset Ω) :
    maskFiber H I ≃ (Fin m→H) × ((Fin (I.card-m) →H) × ({j:Fin n // j∉I}→(Hᶜ : Finset Ω))) :=
  (fiberEquiv H I).trans (((splitHits I hI H).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

theorem selectedHit_is_sample (I : Finset (Fin n)) (hI : m≤I.card) (H : Finset Ω)
    (X : maskFiber H I) (j : Fin m) :
    ((firstHitsEquiv I hI H X).1 j).val = X.val (pickSlots I hI (.inl j)).val := rfl

theorem product_fiber_bound {Y A R : Type*} [Fintype Y] [Fintype A] [Fintype R]
    [DecidableEq A] [DecidableEq R] (e : Y ≃ A × R) (F : Finset Y) (E : Finset A)
    (c : ℝ) (hc : (E.card:ℝ) ≤ c*Fintype.card A) (h : ∀ y∈F,(e y).1 ∈ E) :
    (F.card:ℝ) ≤ c*Fintype.card Y := by
  have inc : F.card ≤ (E ×ˢ (univ:Finset R)).card :=
    card_le_card_of_injOn e (fun y hy=> mem_product.mpr ⟨h y hy,mem_univ _⟩) e.injective.injOn
  rw [card_product,card_univ] at inc
  have hi : (F.card:ℝ)≤E.card*(Fintype.card R:ℝ) := by exact_mod_cast inc
  rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,←mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
end
end StructureCompetition.Angular.WeightedCube
