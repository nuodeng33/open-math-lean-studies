module

public import Ch2Signed4Actual

@[expose] public section
open Polynomial Matrix Filter Topology MultiplicationBudget.AResultant MultiplicationBudget.AQuadric
namespace MultiplicationBudget.Ch2Signed4
noncomputable section
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable (K : Type*) [Field K] [CharZero K]

def statSet := {p : ℝ × ℝ × ℝ // (inp ℝ).stationary p.1 p.2.1 p.2.2}

def rootToStat (x : {l : ℝ // (H ℝ).eval l = 0}) : statSet :=
  ⟨((U ℝ).eval x.val, (inp ℝ).wChart ((U ℝ).eval x.val) x.val, x.val), by
    let d := inp ℝ
    let l := x.val
    let u : ℝ := (U ℝ).eval l
    have hu : u ≠ 0 := root_u_ne l x.property
    have hc : d.resultantPencil.common l u := by rw [pencil_eq ℝ]; exact (root_common l x.property).2
    have hs : d.system ⟨u, d.wChart u l, l, d.multiplier u l⟩ := (d.system_iff_common (general ℝ).k hu).mpr ⟨rfl, rfl, hc⟩
    have hh := (d.high_iff _ (general ℝ).k).mp ((d.high_system _ (general ℝ).k).mpr hs)
    refine ⟨hh.1, ?_⟩
    intro U0 W0 L0 ht
    have he := (d.multiplier_iff (d.multiplier u l)).mp hh.2 U0 W0 L0
    dsimp only [d, l, u] at he
    simpa only [ht, mul_zero, add_zero] using he⟩

theorem rootToStat_values (x : {l : ℝ // (H ℝ).eval l = 0}) :
    (rootToStat x).val = ((U ℝ).eval x.val, (inp ℝ).wChart ((U ℝ).eval x.val) x.val, x.val) := rfl

def statEquiv : {l : ℝ // (H ℝ).eval l = 0} ≃ statSet := Equiv.ofBijective rootToStat (by
  constructor
  · intro x y he
    apply Subtype.ext
    exact congrArg (fun p : statSet => p.val.2.2) he
  · intro p
    rcases p with ⟨⟨u, w, l⟩, hp⟩
    let d := inp ℝ
    obtain ⟨g, hg⟩ := ((d.stationary_iff (general ℝ).k (general ℝ).smooth).mp hp).exists
    have hs : d.system ⟨u, w, l, g⟩ := (d.high_system _ (general ℝ).k).mp hg
    have hc : d.conic l ≠ 0 := open_all ℝ _ hs
    have hu : u ≠ 0 := d.system_u_ne_zero (general ℝ).k _ hs hc
    obtain ⟨hw, hgg, hcom⟩ := (d.system_iff_common (general ℝ).k hu).mp hs
    have hc0 : (pen ℝ).c.eval l ≠ 0 := by rw [← pencil_eq ℝ]; exact (d.conic_ne_iff l).mp hc
    rw [pencil_eq ℝ] at hcom
    obtain ⟨hroot, hU⟩ := common_recovery l u hc0 hcom
    refine ⟨⟨l, hroot⟩, Subtype.ext ?_⟩
    rw [rootToStat_values]
    change ((U ℝ).eval l, d.wChart ((U ℝ).eval l) l, l) = (u, w, l)
    rw [← hU, ← hw])

def exactPoints : Fin 2 ≃ statSet := rootEquiv.trans statEquiv

theorem point_values (i : Fin 2) :
    (exactPoints i).val = ((U ℝ).eval (root i), (inp ℝ).wChart ((U ℝ).eval (root i)) (root i), root i) := rfl

theorem point_signs (i : Fin 2) :
    ARealIndexLocal.hessianSign (inp ℝ) (exactPoints i).val = sgD i ∧
    (if 0 < (exactPoints i).val.1 then (1 : ℤ) else -1) = sgU i := by
  have hu := signU i
  have hd := signD i
  have hne := root_u_ne (root i) (root_spec i).2.2
  have hpow : 0 < ((U ℝ).eval (root i)) ^ 8 := by
    rw [show ((U ℝ).eval (root i)) ^ 8 = (((U ℝ).eval (root i)) ^ 2) ^ 4 by ring]
    exact pow_pos (sq_pos_of_ne_zero hne) _
  rw [root_hessian (root i) (root_spec i).2.2] at hd
  have hs : 0 < ((sgD i) : ℝ) * (inp ℝ).hessian ((U ℝ).eval (root i)) (root i) :=
    (mul_pos_iff_of_pos_left hpow).mp (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hd)
  rw [ARealIndexLocal.hessianSign, point_values]
  fin_cases i <;> norm_num [sgU, sgD] at hu hs ⊢ <;> constructor <;> linarith

theorem signed_table :
    (inp ℝ).disc = (-11228 : ℝ) ∧
    Nat.card statSet = 2 ∧
    (∑ i : Fin 2, ARealIndexLocal.hessianSign (inp ℝ) (exactPoints i).val) = (-2 : ℤ) ∧
    (∑ i : Fin 2, ARealIndexLocal.hessianSign (inp ℝ) (exactPoints i).val *
      (if 0 < (exactPoints i).val.1 then (1 : ℤ) else -1)) = 0 := by
  refine ⟨disc ℝ, (Nat.card_congr exactPoints.symm).trans (by simp), ?_, ?_⟩
  · simp_rw [fun i => (point_signs i).1]
    norm_num [sgD, Fin.sum_univ_succ]
  · simp_rw [fun i => (point_signs i).1, fun i => (point_signs i).2]
    norm_num [sgD, sgU, Fin.sum_univ_succ]

theorem complex_count [IsAlgClosed K] : Nat.card {x : Point K // (inp K).system x} = 22 := by
  let d := inp K
  let e : {x : Point K // d.system x} ≃ d.openSystemSolutions :=
    { toFun := fun x => ⟨x.val, x.property, open_all K x.val x.property⟩,
       invFun := fun x => ⟨x.val, x.property.1⟩,
       left_inv := fun _ => rfl,
       right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  have hg := general K
  have ⟨h1, h2, h3⟩ := conditions K
  apply d.card_openSystemSolutions hg.k hg.t (by dsimp only [d]; rw [val_axis]; norm_num) hg.smooth
  · rw [pencil_eq K]; exact h2
  · rw [pencil_eq K]; exact h3
  · rw [pencil_eq K]; exact h1

theorem complex_count_C : Nat.card {x : Point ℂ // (inp ℂ).system x} = 22 :=
  complex_count ℂ

end
end MultiplicationBudget.Ch2Signed4
