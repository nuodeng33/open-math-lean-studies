import KSFinalPacket32

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Forms
open Polynomial
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

def eraseAxis (i : I) := F.restrict (Finset.univ.erase i)

def marked (i : I) : Fourth K N := (F.ν i)⁻¹ • halfWedge (C.val * F.E i)

def axisLine (i : I) : Module.End K (Square K N) :=
  ((F.ν i * tr K N 1)⁻¹ • ((tr K N).comp (LinearMap.mulLeft K (F.E i)))) |>.smulRight (F.E i)

omit [CharZero K] [Invertible (2:K)] [DecidableEq I] [Fintype I] in
theorem axisLine_apply (i : I) (x : Square K N) :
    axisLine F i x = ((F.ν i * tr K N 1)⁻¹ * tr K N (F.E i * x)) • F.E i := rfl

omit [CharZero K] [Invertible (2:K)] in
theorem packet_restore (i : I) :
    packet (eraseAxis F i) C + marked F C i = packet F C := by
  let f := fun j => marked F C j
  change (∑ j : Finset.univ.erase i, f j.val) + f i = ∑ j, f j
  rw [Finset.sum_coe_sort,Finset.sum_erase_add _ _ (Finset.mem_univ _)]

omit [CharZero K] [Invertible (2:K)] in
theorem line_restore (i : I) :
    (eraseAxis F i).proj (tr K N) + axisLine F i = F.proj (tr K N) := by
  apply LinearMap.ext
  intro x
  let f := fun j => axisLine F j x
  change (∑ j : Finset.univ.erase i, f j.val) + f i = ∑ j, f j
  rw [Finset.sum_coe_sort,Finset.sum_erase_add _ _ (Finset.mem_univ _)]

/-- Compare two ways of recovering exactly the same eight-axis projector.
    The second route adds the four-form contribution of the marked axis and
    subtracts its known trace line after the polynomial. -/
theorem ambient_gain (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : Fintype.card N = 32) (hd : Fintype.card I = 9) (i : I) :
    let F₀ := eraseAxis F i
    let P := F₀.proj (tr K N)
    let Ω := packet F₀ C
    let H := (adjoint C hc).mask
    let R := measure C hc (Ω + marked F C i)
    exactCost C hc P Ω 8 ∧
    (∃ f : Polynomial K, aeval R f * H - axisLine F i = P ∧ f.natDegree = 4) ∧
    (∀ f : Polynomial K, aeval R f * H - axisLine F i = P → 4 ≤ f.natDegree) := by
  have hs : Fintype.card (Finset.univ.erase i) = 8 := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hd]
  refine ⟨cost_eight (eraseAxis F i) C hc (fun j => hf j.val) hn hs,?_⟩
  simp only [sub_eq_iff_eq_add,packet_restore,line_restore]
  exact cost_nine F C hc hf hn hd

end Forms
end
end KSFinal
