import GlyphRadix

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {M : List (I → ℤ)} {B H K : ℤ} {t : I → ℤ}

theorem shortKernel (hp : 0 < H) (hB : 0 ≤ B)
    (hw : 2*B*K < H) (hm : digits M B) (ht : size t ≤ K) :
    dot (weight H M) t = 0 ↔ balanced M t := by
  induction M with
  | nil => simp [balanced,pair_empty]
  | cons a M ih =>
    have h : digits M B := fun b hb => hm b (List.mem_cons_of_mem _ hb)
    have hs := smallDigit (t:=t) (hm a List.mem_cons_self)
    have he : 2 * |dot a t| < H := by
      nlinarith [mul_le_mul_of_nonneg_left ht hB]
    rw [pair_cons]
    constructor
    · intro hx
      obtain ⟨h0,h1⟩ := noCancellations hp he hx
      obtain ⟨h2,h3⟩ := (ih h).mp h0
      refine ⟨h2,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|ha
      · exact h1
      · exact h3 b ha
    · rintro ⟨h0,h1⟩
      rw [(ih h).mpr ⟨h0,fun b hb => h1 b (List.mem_cons_of_mem _ hb)⟩,
          h1 _ List.mem_cons_self]
      ring

omit [Fintype I] in
theorem oddWeight (hh : ∃ z : ℤ, H = 2*z+1)
    (M : List (I → ℤ)) (i : I) : ∃ z : ℤ, weight H M i = 2*z+1 := by
  obtain ⟨b,rfl⟩ := hh
  induction M with
  | nil => exact ⟨0,rfl⟩
  | cons a M ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨b*(2*u+1)+u+a i,?_⟩
    simp only [weight,hu]
    ring

omit [Fintype I] in
theorem bounds (hp : 1 ≤ H) (hK : 0 < K)
    (hw : 2*B*K < H) (hm : digits M B) (i : I) :
    H^M.length ≤ weight H M i ∧
    K*(weight H M i - H^M.length) + 1 ≤ H^M.length := by
  induction M with
  | nil => simp [weight]
  | cons a M ih =>
    obtain ⟨ha,hb⟩ := hm a List.mem_cons_self i
    obtain ⟨hl,hu⟩ := ih (fun b h => hm b (List.mem_cons_of_mem _ h))
    rw [List.length_cons,pow_succ',weight]
    constructor
    · nlinarith
    · have he := mul_le_mul_of_nonneg_left hu (show 0 ≤ H by omega)
      nlinarith [mul_le_mul_of_nonneg_right hb hK.le, show 2*B*K + 1 ≤ H from hw]

end
end FiniteHodge
