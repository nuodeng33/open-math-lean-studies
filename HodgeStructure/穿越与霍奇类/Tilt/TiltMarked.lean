import TiltFrame

namespace TiltChoice
open Matrix Finset
noncomputable section
open PeriodMotion

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {Y : Table} {T : Idx → Table}

abbrev Site := Option (Fin 19)
def axisNo (j : Fin 19) : Idx := ⟨j.val+2,by omega⟩

def asReal (A : Table) := A.map (fun x => (x : ℝ))

def base : Site → Matrix Point Point ℝ
| none => asReal rot
| some i => asReal (Γ (axisNo i) * rot)

def sample (Y : Table) (T : Idx → Table) : Site → Matrix Point Point ℝ
| none => asReal Y
| some i => asReal (T (axisNo i))

@[irreducible] def hol (T : Idx → Table) := (asReal (Γ 1) * asReal (T 0)).trace

@[irreducible] def gap (Y : Table) (T : Idx → Table) (x : Site → ℝ) :=
  cost (shape (switch none base) (sample Y T) (hol T) (signs none)) x

def tilt (i : Fin 19) (r s : ℚ) : Site → ℝ :=
  (r : ℝ) • Pi.single none 1 + (s : ℝ) • Pi.single (some i) 1

/-- The geometric input only asks for agreement at energy equality. -/
def calibrated (Y : Table) (T : Idx → Table) : Prop :=
  (gap Y T (Pi.single none 1) = 0 → centered Y T) ∧
  ∀ j : Fin 19, ∃ r s, s ≠ 0 ∧
       (gap Y T (tilt j r s) = 0 → agreesAt Y T (axisNo j) r s)

theorem hol_nonzero (hp : 0 < hol T) : T 0 ≠ 0 := by
  intro he
  have hz : asReal (0 : Table) = 0 := by ext i j; simp [asReal]
  unfold hol at hp
  rw [he,hz,mul_zero,Matrix.trace_zero] at hp
  exact (lt_irrefl _) hp

theorem from_null (hy : Yᵀ = -Y) (ht : ∀ i, (T i)ᵀ = -(T i))
    (hp : 0 < hol T) (hc : calibrated Y T) (hg : ∀ x, gap Y T x = 0) :
    entire Y T := by
  refine one_per_axis hy ht (hol_nonzero (T := T) hp) (hc.1 (hg _)) ?_
  intro i hi
  let j : Fin 19 := ⟨i.val-2,by omega⟩
  have he : i = axisNo j := Fin.ext (by simp [axisNo,j]; omega)
  obtain ⟨r,s,hs,h⟩ := hc.2 j
  rw [he]
  exact ⟨r,s,hs,h (hg _)⟩

theorem marked (hy : Yᵀ = -Y) (ht : ∀ i, (T i)ᵀ = -(T i))
    (hp : 0 < hol T) (hc : calibrated Y T)
    (ha : positiveNear none base (sample Y T) (hol T) (Pi.single none 1))
    (he : (asReal rot * asReal Y).trace = hol T)
    (h19 : 19 * hol T ≤ ∑ i : Fin 19,
      (asReal (Γ (axisNo i) * rot) * asReal (T (axisNo i))).trace) :
    entire Y T := by
  apply from_null (T := T) (Y := Y) hy ht hp hc
  intro x
  have hs : ∑ i ∈ (univ : Finset Site).erase none, (base i * sample Y T i).trace =
      ∑ i : Fin 19, (asReal (Γ (axisNo i) * rot) * asReal (T (axisNo i))).trace := by
    apply Finset.sum_bij' (fun x _ => x.getD 0) (fun i _ => some i)
    · simp
    · rintro (_|i) hx
      · simp at hx
      · rfl
    · intro j _; rfl
    · rintro (_|i) hx
      · simp at hx
      · rfl
    · simp
  have hc' : ((univ : Finset Site).erase none).card = 19 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,Fintype.card_fin]
  have hd := balanced ha (show (base none * sample Y T none).trace = hol T from he)
    (by rw [hs,hc']; exact_mod_cast h19)
  unfold gap
  rw [hd]
  simp [cost]

end
end TiltChoice
