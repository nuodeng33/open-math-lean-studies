import KSFinalYKernel

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))

open Finset

def exchange₁ : Four N →ₗ[ℚ] Four N where
  toFun p i j k l := p j i k l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def exchange₂ : Four N →ₗ[ℚ] Four N where
  toFun p i j k l := p i k j l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def exchange₃ : Four N →ₗ[ℚ] Four N where
  toFun p i j k l := p i j l k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq N] in
theorem exchange_left (a b c d : Mat N) {p : Four N} (hp : Alt p) :
    exchange₁ (slots a b c d p) = -slots b a c d p := by
  funext i j k l
  change slots a b c d p j i k l = -slots b a c d p i j k l
  rw [slots,slots,Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib,mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [hp.first x y u v]
  ring

omit [DecidableEq N] in
theorem exchange_last (a b c d : Mat N) {p : Four N} (hp : Alt p) :
    exchange₃ (slots a b c d p) = -slots a b d c p := by
  funext i j k l
  change slots a b c d p i j l k = -slots a b d c p i j k l
  simp only [slots,mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [hp.last x y u v]
  ring

omit [DecidableEq N] in
theorem exchange_middle (a b c d : Mat N) {p : Four N} (hp : Alt p) :
    exchange₂ (slots a b c d p) = -slots a c b d p := by
  funext i j k l
  change slots a b c d p i k j l = -slots a c b d p i j k l
  simp only [slots,mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [hp.middle x y u v]
  ring

def orbit (W : Set (Four N)) := Submodule.span ℚ {q : Four N |
    ∃ p∈W, ∃ a∈H, ∃ b∈H, ∃ c∈H, ∃ d∈H, q=slots a b c d p}

variable (W : Set (Four N))

theorem permutes (hp : ∀ p∈W, Alt p) :
    (∀ q∈orbit H W, exchange₁ q∈orbit H W) ∧
    (∀ q∈orbit H W, exchange₂ q∈orbit H W) ∧
    (∀ q∈orbit H W, exchange₃ q∈orbit H W) := by
  have h₁ : orbit H W ≤ (orbit H W).comap exchange₁ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,h,a,ha,b,hb,c,hc',d,hd,rfl⟩
    change exchange₁ _ ∈ orbit H W
    rw [exchange_left _ _ _ _ (hp p h)]
    exact (orbit H W).neg_mem (Submodule.subset_span ⟨p,h,b,hb,a,ha,c,hc',d,hd,rfl⟩)
  have h₂ : orbit H W ≤ (orbit H W).comap exchange₂ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,h,a,ha,b,hb,c,hc',d,hd,rfl⟩
    change exchange₂ _ ∈ orbit H W
    rw [exchange_middle _ _ _ _ (hp p h)]
    exact (orbit H W).neg_mem (Submodule.subset_span ⟨p,h,a,ha,c,hc',b,hb,d,hd,rfl⟩)
  have h₃ : orbit H W ≤ (orbit H W).comap exchange₃ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,h,a,ha,b,hb,c,hc',d,hd,rfl⟩
    change exchange₃ _ ∈ orbit H W
    rw [exchange_last _ _ _ _ (hp p h)]
    exact (orbit H W).neg_mem (Submodule.subset_span ⟨p,h,a,ha,b,hb,d,hd,c,hc',rfl⟩)
  exact ⟨fun _ h => h₁ h,fun _ h => h₂ h,fun _ h => h₃ h⟩

theorem alt_closed (hp : ∀ p∈W, Alt p) {q : Four N} (h : q∈orbit H W) :
    alt q∈orbit H W := by
  obtain ⟨x,y,z⟩ := permutes H W hp
  let T := orbit H W
  let u := q - exchange₁ q - exchange₃ q + exchange₁ (exchange₃ q)
  let v := u + exchange₂ (exchange₁ (exchange₃ (exchange₂ u)))
  have hu : u∈T := T.add_mem (T.sub_mem (T.sub_mem h (x _ h)) (z _ h)) (x _ (z _ h))
  have hv : v∈T := T.add_mem hu (y _ (x _ (z _ (y _ hu))))
  change v - exchange₂ v + exchange₃ (exchange₂ v)∈T
  exact T.add_mem (T.sub_mem hv (y _ hv)) (z _ (y _ hv))

end Layer
end
end KSFinal
