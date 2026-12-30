import WeaveRows

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {M : List (I → ℤ)} {B H K : ℤ} {t : I → ℤ}

theorem momentCode (H : ℤ) (hm : ∀ a ∈ M, dot a (fun i => |t i|) = size t) :
    dot (weight H M) (fun i => |t i|) = midpoint H M.length * size t := by
  induction M with
  | nil => simp only [pair_empty,List.length_nil,midpoint,one_mul,size]
  | cons a M ih =>
    rw [pair_cons,ih (fun b hb => hm b (List.mem_cons_of_mem _ hb)),
      hm a List.mem_cons_self,List.length_cons,midpoint]
    ring

theorem exactPrice {J : Type*} [DecidableEq I] [DecidableEq J]
    {b : I → J} (H : ℤ) (ht : flatOn b t) :
    cost (curveSlots (fees H (table b))) t = rate H (table b).length * size t := by
  unfold cost curveSlots fees
  have h := momentCode (M:=table b) H (tableMoments ht)
  calc
    _ = 6 * dot (weight H (table b)) (fun i => |t i|) - 2 * size t := by
      unfold dot size
      rw [mul_sum,mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [h]; unfold rate; ring

variable {J : Type*} [DecidableEq I] [DecidableEq J]

theorem signedKernel (b : I → J) (hk : 0 < K) (hg : 4*K < H) (hs : size t ≤ K) :
    dot (fees H (table b)) t = 0 ↔ (∑ i,t i) = 0 ∧ flatOn b t := by
  unfold fees
  rw [twice_zero, shortKernel (H:=H) (B:=2) (by omega) (by decide)
      (by omega) (twoBound b) hs,tableKernel]

theorem exactShort (b : I → J) (hk : 0 < K) (hg : 4*K < H)
    {L : ℤ} (hl : L ≤ K * rate H (table b).length) (t : I → ℤ) :
    (dot (fees H (table b)) t = 0 ∧ cost (curveSlots (fees H (table b))) t ≤ L) ↔
      (∑ i,t i) = 0 ∧ flatOn b t ∧ rate H (table b).length * size t ≤ L := by
  constructor
  · rintro ⟨he,hc⟩
    obtain ⟨h0,h1⟩ := (signedKernel b hk hg (longExcluded hk hg (twoBound b)
      (hc.trans hl))).mp he
    exact ⟨h0,h1,(exactPrice H h1).symm.trans_le hc⟩
  · rintro ⟨h0,h1,hc⟩
    have ht : size t ≤ K := by
      have h := hc.trans hl
      rw [mul_comm K] at h
      exact le_of_mul_le_mul_left h (rates hk hg _).1
    exact ⟨(signedKernel b hk hg ht).mpr ⟨h0,h1⟩,(exactPrice H h1).trans_le hc⟩

end
end FiniteHodge
