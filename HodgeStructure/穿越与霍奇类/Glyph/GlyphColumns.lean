import GlyphChart

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {M : List (I → ℤ)} {B H K : ℤ} {t : I → ℤ}

def scaleColumns (v : I → ℤ) (M : List (I → ℤ)) : List (I → ℤ) :=
  M.map fun a i => v i * a i

omit [Fintype I] in
theorem uses_mul {s : Set I} {v : I → ℤ} (hv : ∀ i, v i ≠ 0) (ht : uses s t) :
    uses s (fun i => v i*t i) := by
  constructor
  · intro h
    apply ht.1
    funext i
    have he : v i * t i = 0 := congrFun h i
    exact (mul_eq_zero.mp he).resolve_left (hv i)
  · intro i hi
    simp only [ht.2 i hi,mul_zero]

theorem forward {u v : I → ℤ} {D : ℤ}
    (hu : ∀ t, vanishes M t → dot u t = 0)
    (hD : ∀ i, u i * v i = D) (ht : vanishes M t) :
    balanced (scaleColumns v M) (fun i => u i*t i) := by
  refine ⟨hu t ht,?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  have he : dot (fun i => v i * a i) (fun i => u i * t i) = D * dot a t := by
    unfold dot
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← hD i]
    ring
  rw [he,ht a ha,mul_zero]

theorem backward {v : I → ℤ} (ht : balanced (scaleColumns v M) t) :
    vanishes M (fun i => v i*t i) := by
  intro a ha
  have h := ht.2 (fun i => v i*a i) (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [← h]
  unfold dot
  apply sum_congr rfl
  intro i _
  ring

theorem affineColumns (hm : loopless M) :
    ∃ N : List (I → ℤ), ∀ s, dependent M s ↔ Dep N s := by
  obtain ⟨u,h,hu⟩ := chartNonzero hm
  obtain ⟨D,v,_,hd,hv⟩ := commonProduct u hu
  refine ⟨scaleColumns v M,?_⟩
  intro s
  constructor
  · rintro ⟨t,ht,hz⟩
    exact ⟨_,uses_mul hu ht,forward h hd hz⟩
  · rintro ⟨t,ht,hz⟩
    exact ⟨_,uses_mul hv ht,backward hz⟩

end
end FiniteHodge
