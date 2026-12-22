module

public import RealDegrees.Transfer
public import MatrixCertificates.IntervalRoot

/-! Interval and secant semantics for arbitrary product programs near a dyadic center. -/
@[expose] public section

namespace MultiplicationBudget.RealDegrees
open MatrixCertificates.Dyadic Polynomial

structure Chart (n : ℕ) where
  code : Program
  center : ℕ → ℤ
  slot : ℕ → Option (Fin n)

def rad : ℤ := 2^28
def radI : I := ⟨-rad,rad⟩
noncomputable def radius : ℝ := (rad:ℝ)/(scale:ℝ)
noncomputable def eta : ℝ := (256:ℝ)/(scale:ℝ)

namespace Chart

variable {n : ℕ} (c : Chart n)

def cp (k : ℕ) : I := I.point (c.center k)

def jets (k : ℕ) : Jet n :=
  let v : Jet n := ⟨c.cp k, fun _ => 0⟩
  match c.slot k with
  | none => v
  | some j => v + ⟨radI,fun i => if i=j then 1 else 0⟩

noncomputable def weights (w : V n) (k : ℕ) : ℝ :=
  let v := (c.center k:ℝ)/(scale:ℝ)
  match c.slot k with
  | none => v
  | some j => v + w j

noncomputable def system (w : V n) : V n := values c.code (c.weights w)

def cube (n : ℕ) : Set (V n) := {w | ‖w‖ ≤ radius}

theorem weights_cover (k : ℕ) : Covers (cube n) (c.jets k) (fun w => c.weights w k) := by
  have cc := @Covers.const n (cube n) _ _ (I.mem_point (c.center k))
  cases h : c.slot k with
  | none => simpa only [jets,weights,h,cp] using cc
  | some j =>
    have hr : ∀ w ∈ cube n, radI.Mem (w j) := by
      intro w hw
      have hj : |w j| ≤ radius := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm w j).trans hw
      obtain ⟨lo,hi⟩ := abs_le.mp hj
      have hs := I.scale_pos
      have lo2 : -(rad : ℝ) / (scale : ℝ) ≤ w j := by simpa only [radius,neg_div] using lo
      change w j ≤ (rad : ℝ) / (scale : ℝ) at hi
      exact ⟨by simpa [radI,mul_comm] using (div_le_iff₀ hs).mp lo2,
             by simpa [radI,mul_comm] using (le_div_iff₀ hs).mp hi⟩
    simpa only [jets,weights,h,cp] using cc.add (Covers.param j hr)

theorem system_cover (i : Fin n) :
    Covers (cube n) (values c.code c.jets i) (fun w => c.system w i) := by
  let params (k : ℕ) : V n → ℝ := fun w => c.weights w k
  have h := values_rel (Covers (cube n)) Covers.zero Covers.one
    (fun {_ _ _ _} hu hv => hu.add hv) (fun {_ _ _ _} hu hv => hu.mul hv)
    c.jets params c.weights_cover c.code i
  have eq : values c.code params i = (fun w => c.system w i) := by
    funext w
    exact values_rel (fun (f : V n → ℝ) (a : ℝ) => f w = a) rfl rfl
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· + ·) h1 h2) (fun {_ _ _ _} h1 h2 => congrArg₂ (· * ·) h1 h2)
      params (c.weights w) (fun _=>rfl) c.code i
  rw [eq] at h
  exact h

theorem system_center (i : Fin n) :
    (values c.code c.cp i).Mem (c.system 0 i) := by
  apply values_rel I.Mem I.mem_zero I.mem_one
    (fun {_ _ _ _} h1 h2=>h1.add h2) (fun {_ _ _ _} h1 h2=>h1.mul h2)
  intro k
  cases h : c.slot k <;> simpa [weights,h,cp] using I.mem_point (c.center k)

end Chart

end MultiplicationBudget.RealDegrees
