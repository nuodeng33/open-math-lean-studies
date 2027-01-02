module

public import LogRank.MicaCosts
public import LogRank.JadeWord

/-! The physical coefficient tensors have the exact permutation invariance needed by the selection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}

open Square.Fast.Brook (pair₁_read)

theorem read_sym (A : Op Z h) (g : Key Z h → ℝ) (n : ℕ) : Sym (read A g n) := by
  intro e x
  rw [← pair₁_read,← pair₁_read]
  congr 1
  refine Fintype.prod_equiv e _ _ ?_
  intro i
  rfl

def physicalPacket (r : ℝ) (g : Key Z h → ℝ) : Packet (Key Z h) where
  form n := r^(n+1) • read (Brook.letter (1 : Op Z h)) g (n+1)
  sym n := by
    intro e x
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [read_sym (Brook.letter (1 : Op Z h)) g (n+1) e x]

abbrev Ray (u : Key Z h → ℝ) (N j : ℕ) :=
  {w : Key Z h → ℝ // en w ≤ 1 ∧ Arc.G u N j *ᵥ w = w}

def atom (w : Ray u N j) := kernel (down Z h *ᵥ w.val)

theorem ray_zero (hj : j ≤ N) (w : Ray u N j) :
    (down Z h *ᵥ w.val) (Jet.empty Z h) = 0 := by
  have hv := Arc.G_down_probe u hj
  have hw : (down Z h * Arc.G u N j) *ᵥ w.val = down Z h *ᵥ w.val := by
    rw [← mulVec_mulVec,w.property.2]
  rw [← hw]
  simp [mulVec,dotProduct,hv.empty]

theorem recover_atom (hj : j ≤ N) (w : Ray u N j) :
    atom w *ᵥ Jet.one Z h = w.val := by
  have h₁ := Jade.unit_factor (ray_zero hj w)
  rw [mulVec_mulVec,Sobolev.left,one_mulVec] at h₁
  have he := congrArg (fun M : Op Z h => M.col (Jet.empty Z h)) h₁
  change kernel _ *ᵥ (Jade.spike (Jet.one Z h)).col _ = (Jade.spike w.val).col _ at he
  have hz (x : Key Z h → ℝ) : (Jade.spike x).col (Jet.empty Z h) = x := by
    funext i
    simp [Jade.spike,vecMulVec_apply,Jet.one]
  rw [hz,hz] at he
  exact he

theorem detects (u : Key Z h → ℝ) (hj : j ≤ N) :
    Detects (atom (u := u) (N := N) (j := j)) Subtype.val := by
  refine ⟨fun w => w.property.1,?_⟩
  intro w x
  have he : w.val ⬝ᵥ x = (atom w)ᵀ *ᵥ x ⬝ᵥ Jet.one Z h := by
    rw [← adjoint, recover_atom hj w,dotProduct_comm]
  rw [he]
  have hx : ((atom w)ᵀ *ᵥ x ⬝ᵥ Jet.one Z h)^2 ≤ en ((atom w)ᵀ *ᵥ x) * en (Jet.one Z h) :=
    Angle.cs _ _
  rwa [one_en,mul_one] at hx

end LogRank.Mica
