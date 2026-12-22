module

public import StructureCompetition.PencilSelection.RowTable
public import StructureCompetition.ThreeShared.Flag

/-!
# The moving prefixes at the explicit real flag

ONE-DIRECTION-SHARED.md §§1–2 and THREE-SHARED.md §§1–2.
Only the limiting polynomials are prescribed. In particular the
fourth varying register is allowed to have degree sixteen.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

structure Data where
  τ : ℝ
  h : ℝ[X]
  t : ℝ[X]

def origin : Data := ⟨0,H,T⟩
abbrev Data.q (D : Data) := tilted D.τ
abbrev Data.e (D : Data) := drift D.τ
abbrev Data.u (D : Data) := augment D.e D.h
abbrev Data.v (D : Data) := augment D.u D.t

def Valid (D : Data) : Prop :=
  D.h ∈ D.e*D.e ∧ D.t ∈ D.u*D.u

structure Near (B : ℕ → Data) : Prop where
  tau : Tendsto (fun n => (B n).τ) atTop (𝓝 0)
  octic : CoeffLimit (fun n => (B n).h) H
  fourth : CoeffLimit (fun n => (B n).t) T
  valid : ∀ᶠ n in atTop, Valid (B n)

lemma origin_q : origin.q = X^4 := by simp [origin,Data.q,tilted]
lemma origin_e : origin.e = early := by
  change augment first origin.q = _
  rw [origin_q]

lemma origin_u : origin.u = P.U := by
  change augment origin.e H = _
  rw [origin_e]

lemma origin_v : origin.v = V := by
  change augment origin.u T = _
  rw [origin_u]

lemma x_mem_first : (X : ℝ[X]) ∈ first := old_mem initial_X
lemma x2_mem_first : (X^2 : ℝ[X]) ∈ first := new_mem _ _

lemma origin_valid : Valid origin := by
  obtain ⟨f,hf,g,hg,he⟩ := octic_product P
  have hx : H ∈ early * early := by
    have hz := within_square early_one he
    simpa only [sub_add_cancel] using
      (early*early).add_mem hz (mul_mem_mul hf hg)
  unfold Valid
  rw [origin_e,origin_u]
  exact ⟨hx,mul_mem_mul (H_mem P) (early_le_U P (L_mem P))⟩

variable {B : ℕ → Data} {D : Data} {V4 : ℕ → Reg}

theorem normal_data (h : NormalPrefix P V4) :
    ∃ B : ℕ → Data, Near B ∧ V4 =ᶠ[atTop] (fun n => (B n).v) := by
  obtain ⟨τ,f,g,hτ,hf,hg,he⟩ := h
  exact ⟨fun n => ⟨τ n,f n,g n⟩,⟨hτ,hf,hg,he.mono fun _ h => ⟨h.1,h.2.1⟩⟩,
    he.mono fun _ h => h.2.2⟩

theorem Near.quartic (hb : Near B) : CoeffLimit (fun n => (B n).q) origin.q :=
  origin_q.symm ▸ limit_tilted hb.tau

theorem Near.track_e (hb : Near B) :
    Tracked (fun n => (B n).e) origin.e [4,2,1,0] :=
  tracked_first.step hb.quartic (by change origin.q.natDegree = 4; rw [origin_q,natDegree_X_pow]) (by decide) (by decide)

theorem Near.track_u (hb : Near B) :
    Tracked (fun n => (B n).u) origin.u [8,4,2,1,0] :=
  hb.track_e.step hb.octic (degree_H P) (by decide) (by decide)

theorem Near.track_v (hb : Near B) :
    Tracked (fun n => (B n).v) origin.v [12,8,4,2,1,0] :=
  hb.track_u.step hb.fourth (degree_T P) (by decide) (by decide)

theorem square_mono {E F : Reg} (h : E ≤ F) : E*E ≤ F*F :=
  Submodule.mul_le.mpr fun _ hx _ hy => mul_mem_mul (h hx) (h hy)

theorem e_u (D : Data) : D.e ≤ D.u := le_sup_left
theorem u_v (D : Data) : D.u ≤ D.v := le_sup_left
theorem e_v (D : Data) : D.e ≤ D.v := (e_u D).trans (u_v D)

lemma D_one (D : Data) : 1 ∈ D.e := old_mem (old_mem initial_one)
lemma D_X (D : Data) : (X : ℝ[X]) ∈ D.e := old_mem x_mem_first
lemma D_S (D : Data) : (X^2 : ℝ[X]) ∈ D.e := old_mem x2_mem_first
lemma D_Q (D : Data) : D.q ∈ D.e := new_mem _ _
lemma D_H (D : Data) : D.h ∈ D.u := new_mem _ _
lemma D_T (D : Data) : D.t ∈ D.v := new_mem _ _

theorem Valid.u_size (h : Valid D) : Sized (D.u*D.u) 12 :=
  square_step (drift_size D.τ) (drift_square_size D.τ) (D_one D) h.1

theorem Valid.v_size (h : Valid D) : Sized (D.v*D.v) 17 :=
  square_step ((drift_size D.τ).addColumn _) h.u_size (e_u D (D_one D)) h.2

theorem Valid.u_le (h : Valid D) : D.u ≤ D.e*D.e :=
  augment_le (within_square (D_one D)) h.1

theorem Valid.v_le (h : Valid D) : D.v ≤ D.u*D.u :=
  augment_le (within_square (e_u D (D_one D))) h.2

end
end StructureCompetition.PencilSelection
