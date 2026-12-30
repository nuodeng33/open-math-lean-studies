import GlyphCost

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {M : List (I → ℤ)} {B H K : ℤ} {t : I → ℤ}
/-- Parameters of a triple cover of bidegree (3,3m) over a rational base. -/
def slots (m : I → ℤ) (i : I) : ℤ := 12 * m i - 2
def gap (m : I → ℤ) (i : I) : ℤ := 4 * m i - 2

def Realizes (M : List (I → ℤ)) (K R : ℤ) (m : I → ℤ) : Prop :=
  (∀ i, 1 ≤ m i) ∧ Window (slots m) R K ∧
  ∀ L : ℤ, L ≤ K → ∀ t : I → ℤ,
    (dot (gap m) t = 0 ∧ cost (slots m) t < (L+1)*R) ↔ (balanced M t ∧ size t ≤ L)

theorem twice_zero (u t : I → ℤ) :
    dot (fun i => 2 * u i) t = 0 ↔ dot u t = 0 := by
  have h : dot (fun i => 2 * u i) t = 2 * dot u t := by
    simp only [dot, mul_assoc, mul_sum]
  rw [h]
  omega

omit [Fintype I] in
theorem convertDegree {u : I → ℤ} (ho : ∀ i, ∃ z : ℤ, u i = 2*z+1)
    (hu : ∀ i, 1 ≤ u i) :
    ∃ m : I → ℤ, (∀ i, 1 ≤ m i) ∧ slots m = (fun i => 6*u i+4) ∧
       gap m = (fun i => 2*u i) := by
  choose z hz using ho
  refine ⟨fun i => z i + 1,?_,?_,?_⟩
  · intro i
    dsimp
    linarith [hz i,hu i]
  · funext i
    simp only [slots,hz i]
    ring
  · funext i
    simp only [gap,hz i]
    ring

theorem surface (hp : 1 ≤ H) (ho : ∃ z : ℤ, H = 2*z+1) (hk : 0 < K) (hB : 0 ≤ B)
    (hw : 2*B*K < H) (hm : digits M B) :
    ∃ m : I → ℤ, Realizes M K (6*H^M.length+4) m := by
  have he : 1 ≤ H ^ M.length := by
    have : 0 < H := hp
    exact pow_pos this _
  obtain ⟨m,hm',hs,hg⟩ := convertDegree (oddWeight ho M) (fun i =>
      he.trans (bounds hp hk hw hm i).1)
  have hf := slotWindow hp hk hw hm
  refine ⟨m,hm',by rw [hs]; exact hf,?_⟩
  intro L hl t
  rw [hg, hs, twice_zero, exactBudget hf hk hl]
  constructor
  · rintro ⟨hz,ht⟩
    exact ⟨(shortKernel hp hB hw hm (ht.trans hl)).mp hz,ht⟩
  · rintro ⟨hz,ht⟩
    exact ⟨(shortKernel hp hB hw hm (ht.trans hl)).mpr hz,ht⟩

theorem simultaneous (hk : 0 < K) (hB : 0 ≤ B) (hm : digits M B) :
    ∃ (R : ℤ) (m : I → ℤ), Realizes M K R m := by
  refine ⟨6*(2*B*K+1)^M.length+4,?_⟩
  exact surface (H:=2*B*K+1) (by nlinarith) ⟨B*K,by ring⟩ hk hB (by omega) hm

end
end FiniteHodge
