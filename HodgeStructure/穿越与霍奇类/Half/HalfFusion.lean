import HalfTransfer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
open Finset StructureCompetition Module
namespace HalfTest

variable {ι J D : Type} [Fintype ι] [DecidableEq ι]

def reSpan (P : J → Submodule ℝ (ι → ℝ)) (a : J) : Set (V ι) :=
  { z | (fun i => (z i).re) ∈ P a ∧ (fun i => (z i).im) ∈ P a }

omit [DecidableEq ι] in
theorem fusion [Nonempty J] (P : J → Submodule ℝ (ι → ℝ))
    (hd : Directed (· ≤ ·) P) : ∃ a, P a = ⨆ j, P j := by
  let r (j : J) := finrank ℝ (P j)
  have hf : (Set.range r).Finite := by
    apply (Set.finite_Iic (finrank ℝ (ι → ℝ))).subset
    rintro _ ⟨a,rfl⟩
    exact (P a).finrank_le
  have hn : hf.toFinset.Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty J›
    exact ⟨r a,hf.mem_toFinset.mpr (Set.mem_range_self a)⟩
  obtain ⟨n,h,ha⟩ := hf.toFinset.exists_max_image id hn
  obtain ⟨a,rfl⟩ := hf.mem_toFinset.mp h
  refine ⟨a,le_antisymm (le_iSup P a) (iSup_le fun j => ?_)⟩
  obtain ⟨k,u,v⟩ := hd a j
  have e : P a = P k :=
    Submodule.eq_of_le_of_finrank_le u (ha _ (hf.mem_toFinset.mpr (Set.mem_range_self k)))
  exact v.trans e.ge

theorem blocker (P : J → Submodule ℝ (ι → ℝ)) (h : (⨆ j, P j) ≠ ⊤) :
    ∃ s : Finset ι, ∀ a, 1/2 ≤ strategyErr (reSpan P) a (bits s) := by
  obtain ⟨x,hx,hz⟩ := functional _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨s,hs⟩ := splitSix x hx
  refine ⟨s,fun a => ?_⟩
  have hn : Normal (reSpan P a) x :=
    ⟨hx,fun z h' => hz _ ((le_iSup P a) h'.1)⟩
  have hne : (reSpan P a).Nonempty :=
    ⟨0,by simp [reSpan,show (fun _ : ι => (0 : ℝ)) = 0 from rfl]⟩
  exact point hn hne s (by linarith)

variable {Y : D → Type} (F : ∀ d, ℝ → Y d → V ι → ℝ)

def adaptive : Prop :=
  ∀ s : Finset ι, ∃ d, ∀ t : ℝ, 0 < t → ∃ y, F d t y (bits s) < 1/2

def uniform : Prop :=
  ∃ d, ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
    ∃ y, ∀ s : Finset ι, F d t y (bits s) ≤ ε

omit [Fintype ι] in
theorem adapt (h : uniform F) : adaptive F := by
  obtain ⟨d,hd⟩ := h
  intro s
  refine ⟨d,fun t ht => ?_⟩
  obtain ⟨y,hy⟩ := hd t ht (1/4) (by norm_num)
  exact ⟨y,(hy s).trans_lt (by norm_num)⟩

end HalfTest
