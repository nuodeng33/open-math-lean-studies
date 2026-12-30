import ChordWord

namespace CycleRead
open Polynomial Finset
noncomputable section

variable {m h d : ℕ} {c : ℤ}

def erase (i j : Fin (d+1)) (b u : ℤ[X]) : Row d
  | none => b
  | some k => b + ((if k=j then u else 0) - (if k=i then b else 0))

theorem erase_score (m : ℕ) (c : ℤ) (i j : Fin (d+1)) (b u : ℤ[X]) :
    score m c (erase i j b u) = ray m c j * u - ray m c i * b := by
  simp only [score,joint,erase,add_sub_cancel_left,mul_sub,mul_ite,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',mem_univ,ite_true]

theorem erase_ok (i j : Fin (d+1)) (hn : i ≠ j) (b u : ℤ[X])
    (he : ray m c i * b = ray m c j * u) :
    small m h c (erase i j b u) := by
  refine ⟨?_,some i,?_⟩
  · rw [balanced,erase_score,he,sub_self]
    exact dvd_zero _
  · simp [erase,hn]

theorem decomposition (h1 : 0 < d) {b : ℤ[X]} (hb : (m : ℤ) ∣ b.eval (-1)) :
    ∃ P Q : Row d, small m h c P ∧ small m h c Q ∧ P none + Q none = b := by
  let i : Fin (d+1) := ⟨0,by omega⟩
  let j : Fin (d+1) := ⟨1,by omega⟩
  have hne : i ≠ j := by intro he; have := congrArg Fin.val he; change 0=1 at this;omega
  have ht := neighboring m c i j rfl
  obtain ⟨w,hw⟩ := (read_centre m b c).mpr hb
  obtain ⟨U,hU⟩ := (show X-C (centre m c) ∣ b - C (b.eval (centre m c)) from X_sub_C_dvd_sub_C_eval ..)
  refine ⟨erase i j (step m c * U) (C (m : ℤ) * U),
    erase j i (C (m : ℤ)*C w) (step m c*C w), ?_,?_,?_⟩
  · apply erase_ok i j hne
    rw [←mul_assoc, mul_comm _ (step m c),ht]
    ring
  · apply erase_ok j i hne.symm
    rw [←mul_assoc,mul_comm _ (C (m : ℤ)),←ht]
    ring
  · rw [hw,map_mul] at hU
    change (X-C (centre m c))*U+C (m : ℤ)*C w=b
    rw [← hU, sub_add_cancel]

end
end CycleRead
