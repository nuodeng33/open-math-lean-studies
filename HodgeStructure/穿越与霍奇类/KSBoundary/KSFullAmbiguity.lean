import KSFullShear
import Mathlib.Tactic.Linarith

namespace KSShear
open KSClifford Finset
noncomputable section
variable {K : Type*} [Field K]

abbrev Frame (K : Type*) [Field K] := KSClifford.System K (Fin 2) (Fin 4)

def plane (F : Frame K) := {M : A K | ∃ v : Fin 2 → K, M = ∑ i, v i • F.E i}

def row (F : Frame K) (u : A K) : A K := (4:K)⁻¹ • F.signal u

theorem any_member (t : K) : Y t ∈ plane (system t) := by
  refine ⟨![0,1],?_⟩
  rw [Fin.sum_univ_two]
  change Y t = (0:K) • X K + (1:K) • Y t
  rw [zero_smul,one_smul,zero_add]

theorem determines (s t : K) : Y s ∈ plane (system t) ↔ s = t := by
  constructor
  · rintro ⟨v,h⟩
    rw [Fin.sum_univ_two] at h
    change Y s = v 0 • X K + v 1 • Y t at h
    have a := congrFun (congrFun h 0) 2
    have b := congrFun (congrFun h 0) 3
    simp [X,Y] at a b
    rw [←a] at b
    simpa using b
  · intro h
    subst s
    exact any_member t

theorem family_injective : Function.Injective (fun t : K => plane (system t)) := by
  intro s t h
  change plane (system s) = plane (system t) at h
  apply (determines s t).mp
  rw [← h]
  exact any_member s

theorem no_recovery :
    ¬∃ f : A K → A K → (Fin 2 → K) → Tensor K (Fin 4) → Set (A K),
      ∀ F : Frame K, f F.χ F.dual F.ν F.omega = plane F := by
  rintro ⟨f,h⟩
  have h0 := h (system (0:K))
  have h1 := h (system (1:K))
  rw [constant] at h1
  have h' : plane (system (1:K)) = plane (system (0:K)) := h1.symm.trans h0
  exact one_ne_zero (family_injective h')

theorem crossTrace (K : Type*) [Field K] :
    (X K * Y (0:K)).trace = 0 := by
  simp [X,Y,Matrix.trace,Fin.sum_univ_four]

theorem traceFour (t : K) : (Y t * Y (0:K)).trace = 4 := by
  simp [Y,Matrix.trace,Fin.sum_univ_four]
  ring

theorem exact_signal (t : K) : (system t).signal (Y 0) = (4:K) • Y t := by
  rw [KSClifford.System.signal_apply,Fin.sum_univ_two]
  change ((1:K)⁻¹ * (X K * Y (0:K)).trace) • X K +
     ((1:K)⁻¹ * (Y t * Y (0:K)).trace) • Y t = _
  rw [traceFour,crossTrace,mul_zero,zero_smul,zero_add,inv_one,one_mul]

variable [CharZero K]

theorem read_all (t : K) : row (system t) (Y 0) = Y t := by
  rw [row,exact_signal,inv_smul_smul₀ (by norm_num : (4:K) ≠ 0)]

theorem arbitrary_value (t : K) : row (system t) (Y 0) 0 3 = t := by
  rw [read_all]
  rfl

/-- Even after fixing both forms, the inverse duality and the complete
metric, the range of one normalized response coordinate is the field. -/
theorem full_ambiguity :
    ∀ t : K, ∃ F : Frame K, F.χ = (system (0:K)).χ ∧ F.dual = (system (0:K)).dual ∧
      F.ν = (system (0:K)).ν ∧ F.omega = (system (0:K)).omega ∧
        row F (Y 0) 0 3 = t :=
  fun t => ⟨system t,rfl,rfl,rfl,constant t,arbitrary_value t⟩

/-- Every error value can be attained by any predictor, even if its
input includes the full inverse duality and the diagonal metric. -/
theorem arbitrary_error
    (f : A K → A K → (Fin 2 → K) → Tensor K (Fin 4) → K) (b : K) :
    ∃ F : Frame K, row F (Y 0) 0 3 - f F.χ F.dual F.ν F.omega = b := by
  let F0 := system (0:K)
  obtain ⟨F,h1,h2,h3,h4,h5⟩ := full_ambiguity (b + f F0.χ F0.dual F0.ν F0.omega)
  exact ⟨F,by rw [h5,h1,h2,h3,h4,add_sub_cancel_right]⟩

theorem unbounded [LinearOrder K] [IsStrictOrderedRing K]
    (f : A K → A K → (Fin 2 → K) → Tensor K (Fin 4) → K) (b : K) :
    ∃ F : Frame K, b < |row F (Y 0) 0 3 - f F.χ F.dual F.ν F.omega| := by
  obtain ⟨F,h⟩ := arbitrary_error f (b+1)
  exact ⟨F,by rw [h]; exact lt_of_lt_of_le (lt_add_one b) (le_abs_self _)⟩

end
end KSShear
