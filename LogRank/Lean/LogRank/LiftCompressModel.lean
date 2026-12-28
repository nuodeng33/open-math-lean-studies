module

public import LogRank.LiftPoint
public import LogRank.LiftCompressShape

/-! Closed operations for polynomial representations on sums of at most s lifted points. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest.Blocks

open Finset Matrix Jet
open scoped Classical

variable {I : Type} [Fintype I] {b d s k l : ℕ}

abbrev OnSums (I : Type) := (h : ℕ) → (Fin h → I → ℝ) → ℝ

def Model (b d s k : ℕ) (f : OnSums I) : Prop :=
  ∃ u : Key (Key I b) d → ℝ, DegreeLE u k ∧
    ∀ h, h ≤ s → ∀ x : Fin h → I → ℝ, Jet.eval (∑ i, liftPoint b (x i)) ⬝ᵥ u = f h x

variable {f g : OnSums I}

theorem Model.mono (hf : Model b d s k f) (h : k ≤ l) : Model b d s l f := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨u,fun w hw => hu w (h.trans_lt hw),he⟩

theorem Model.zero : Model b d s k (fun _ (_ : Fin _ → I → ℝ) => 0) :=
  ⟨0,fun _ _ => rfl,fun _ _ _ => dotProduct_zero _⟩

theorem Model.one : Model b d s 0 (fun _ (_ : Fin _ → I → ℝ) => 1) := by
  refine ⟨Jet.one _ _,degreeLE_one _ _,fun _ _ _ => ?_⟩
  rw [dotProduct_comm,one_dot,eval_empty]

theorem Model.add (hf : Model b d s k f) (hg : Model b d s k g) :
    Model b d s k (fun h x => f h x + g h x) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  refine ⟨u+v,?_,fun h hh x => ?_⟩
  · intro w hw
    rw [Pi.add_apply,hu w hw,hv w hw,zero_add]
  rw [dotProduct_add,he h hh,he' h hh]

theorem Model.sub (hf : Model b d s k f) (hg : Model b d s k g) :
    Model b d s k (fun h x => f h x - g h x) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  refine ⟨u-v,?_,fun h hh x => ?_⟩
  · intro w hw
    rw [Pi.sub_apply,hu w hw,hv w hw,sub_zero]
  rw [dotProduct_sub,he h hh,he' h hh]

theorem Model.mul (hf : Model b d s k f) (hg : Model b d s l g) (hkl : k+l ≤ d) :
    Model b d s (k+l) (fun h x => f h x * g h x) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  refine ⟨concat u v,hu.concat hv,fun h hh x => ?_⟩
  rw [concat_eval _ hu hv hkl,he h hh,he' h hh]

theorem Model.list {J : Type} (L : List J) (f : J → OnSums I)
    (hf : ∀ a ∈ L, Model b d s k (f a)) :
    Model b d s k (fun h x => (L.map fun a => f a h x).sum) := by
  induction L with
  | nil => exact Model.zero
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (hf a (by simp)).add (ih (fun i hi => hf i (by simp [hi])))

theorem Model.eq (hf : Model b d s k f)
    (he : ∀ h, h ≤ s → ∀ x, f h x = g h x) : Model b d s k g := by
  obtain ⟨u,hu,hv⟩ := hf
  exact ⟨u,hu,fun h hh x => (hv h hh x).trans (he h hh x)⟩

theorem Model.word (u : List I) (hu : u.length ≤ b) (hne : u.length ≠ 0) (hd : 1 ≤ d) :
    Model b d s 1 (fun _ x => powerSum x univ u) := by
  let w : Key I b := ⟨u,hu⟩
  let a : Key (Key I b) d := ⟨[w],hd⟩
  refine ⟨Pi.single a 1,?_,fun h _ x => ?_⟩
  · intro i hi
    apply Pi.single_eq_of_ne
    intro hi'
    subst i
    exact (lt_irrefl 1) hi
  rw [dotProduct_single,mul_one]
  change ([w].map (∑ i, liftPoint b (x i))).prod = _
  rw [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Finset.sum_apply]
  exact sum_congr rfl fun i _ => ite_eq_right hne

end LogRank.NilTest.Blocks
