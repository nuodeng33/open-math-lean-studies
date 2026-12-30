import KSFinalUcOrbit

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

open SpectralMenu

/-- For every finite incidence pattern with k=r+2 labels and no empty
    request there is a family of genuine admissible words with identical
    size, cost and full orbit. The joint exact sharing pattern and all
    intrinsic zero-error menu thresholds are the prescribed ones. -/
theorem realize (r N : ℕ) (F : Tag r→Fin N→Prop) (hF : ∀ i, ∃ j,F j i) :
    ∃ S : Fin N→Word,
      (∀ i,(S i).card=8*(r+2) ∧ (∀ x∈S i, live (r+2) x) ∧ allSigns (r+2) (S i) ∧
        Function.Injective (conjugate (r+2) (S i)) ∧ Best (r+2) (S i) (2*(r+2)-1)) ∧
      (∀ I : Finset (Fin N),
        (∃ p : Price (r+2),∀ i∈I,quote p (S i)=((2*(r+2)-1:ℕ):ℝ)) ↔
        (∃ j,∀ i∈I,F j i)) ∧
      (0<N → ∀ j : ℕ, 0<j →
        Intrinsic (accepts (r+2) S (fun _ => 2*(r+2)-1) 0) j
          (if Covers F j then 0 else 1)) := by
  obtain ⟨W,h⟩ := team_exists r
  let S := fun i => target W (r+2) (binary F i)
  have h0 := form h (binary_total F) (binary_zero hF)
  have hl : size r (r+2)=8*(r+2) := by unfold size;omega
  have hp : price r (r+2)=2*(r+2)-1 := by unfold price;omega
  refine ⟨S,?_,?_,?_⟩
  · intro i
    obtain ⟨he,hs,ha,hm⟩ := h0 i
    exact ⟨he.trans hl,hs,ha,injective h _ _,by rw [← hp];exact hm⟩
  · intro I
    rw [← hp]
    have he := common h (binary_total F) I
    rw [pure_binary] at he
    refine Iff.trans ?_ he
    exact exists_congr fun p => forall_congr' fun i => forall_congr' fun _ =>
      quote_exact (h0 i).2.2.2
  intro hN j hj
  have hh := pure_intrinsic h (binary_total F) hN hj
  rw [physical,hp,pure_binary] at hh
  exact hh

end UniversalCost
end
end KSFinal
