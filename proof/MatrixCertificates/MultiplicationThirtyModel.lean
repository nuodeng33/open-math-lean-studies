module

public import MatrixCertificates.MultiplicationThirtyData
public import MatrixCertificates.MultiplicationThirtyRel

@[expose] public section

namespace MultiplicationBudget.Degree30
open MatrixCertificates.Dyadic

abbrev Vec := Fin 31 → ℝ
noncomputable def radius : ℝ := (radiusRaw : ℝ) / (scale : ℝ)
noncomputable def eta : ℝ := (etaRaw : ℝ) / (scale : ℝ)
def radI : I := ⟨-radiusRaw,radiusRaw⟩
def cube : Set Vec := {w | ∀ i, |w i| ≤ radius}

def cp (k : Fin 35) : I := I.point (centerRaw k)
def inputJet (k : Fin 35) : Jet 31 :=
  let c : Jet 31 := ⟨cp k, fun _ => 0⟩
  match slot k with
  | none => c
  | some j => c + ⟨radI,fun i => if i=j then 1 else 0⟩

noncomputable def par (w : Vec) (k : Fin 35) : ℝ :=
  let c := (centerRaw k : ℝ) / (scale : ℝ)
  match slot k with
  | none => c
  | some j => c + w j

noncomputable def system (w : Vec) : Vec := chart (par w)

def target (i : Fin 31) : ℝ := if i=30 then 1 else 0

theorem cube_zero : (0 : Vec) ∈ cube := by
  intro j
  simp only [Pi.zero_apply,abs_zero]
  norm_num [radius,radiusRaw,scale]

theorem input_cover (k : Fin 35) : Covers cube (inputJet k) (fun w => par w k) := by
  have cc := @Covers.const 31 cube _ _ (I.mem_point (centerRaw k))
  cases h : slot k with
  | none => simpa only [inputJet,par,h,cp] using cc
  | some j =>
    have hr : ∀ w ∈ cube, radI.Mem (w j) := by
      intro w hw
      obtain ⟨lo,hi⟩ := abs_le.mp (hw j)
      have hs := I.scale_pos
      have lo2 : -(radiusRaw : ℝ) / (scale : ℝ) ≤ w j := by simpa only [radius,neg_div] using lo
      change w j ≤ (radiusRaw : ℝ) / (scale : ℝ) at hi
      exact ⟨by simpa [radI,mul_comm] using (div_le_iff₀ hs).mp lo2,
             by simpa [radI,mul_comm] using (le_div_iff₀ hs).mp hi⟩
    simpa only [inputJet,par,h,cp] using cc.add (Covers.param j hr)

theorem system_cover (i : Fin 31) : Covers cube (chart inputJet i) (fun w => system w i) := by
  let params (k : Fin 35) : Vec → ℝ := fun w => par w k
  have h := chart_rel (Covers cube) Covers.zero Covers.one
    (fun {_ _ _ _} hu hv => hu.add hv) (fun {_ _ _ _} hu hv => hu.mul hv) inputJet params input_cover i
  have eq : chart params i = (fun w => system w i) := by
    funext w
    exact chart_rel (fun (f : Vec → ℝ) (a : ℝ) => f w = a) rfl rfl
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· + ·) h1 h2) (fun {_ _ _ _} h1 h2 => congrArg₂ (· * ·) h1 h2)
      params (par w) (fun _=>rfl) i
  rw [eq] at h
  exact h

theorem system_center (i : Fin 31) : (chart cp i).Mem (system 0 i) := by
  apply chart_rel I.Mem I.mem_zero I.mem_one (fun {_ _ _ _} h1 h2=>h1.add h2) (fun {_ _ _ _} h1 h2=>h1.mul h2)
  intro k
  cases h : slot k <;> simpa [par,h,cp] using I.mem_point (centerRaw k)

end MultiplicationBudget.Degree30
