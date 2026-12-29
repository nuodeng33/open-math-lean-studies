module

public import LogRank.FibreBasis

/-! Integrating the coordinate increments constructs the additive model for each position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


theorem integrate {x₀ : X} {V : Input s q X → ℝ} (h : cross s q x₀ V = 0)
    (j : Fin s) (x : Fin q → X) :
    V (j,x) - V (j,fun _ => x₀) = tally x (component x₀ j V) := by
  let p (U : Finset (Fin q)) (i : Fin q) := if i ∈ U then x i else x₀
  have he (U : Finset (Fin q)) : V (j,p U) - V (j,fun _ => x₀) =
      ∑ i ∈ U, component x₀ j V (i,x i) := by
    induction U using Finset.induction_on with
    | empty => simp [show p ∅ = fun _ => x₀ by ext; simp [p]]
    | @insert i U hi ih =>
      have hv : V (j,Function.update (p U) i (x i)) - V (j,Function.update (p U) i x₀)
          = component x₀ j V (i,x i) := sub_eq_zero.mp (congrFun h ((j,p U),i,x i))
      have hl : Function.update (p U) i (x i) = p (insert i U) := by
        funext r
        by_cases hr : r=i <;> simp [p,hr]
      have hr : Function.update (p U) i x₀ = p U := by
        funext r
        by_cases hu : r=i <;> simp [p,hu,hi]
      rw [hl,hr] at hv
      rw [sum_insert hi,← hv,← ih]
      ring
  specialize he univ
  rw [show p univ = x by ext; simp [p]] at he
  exact he

variable {f : X → Y → Bool} {g : Input s q X → B → Bool} {e : Query s q Y → B}

theorem models [Fintype X] [Fintype B] (f : X → Y → Bool) [Fintype Y]
    (he : Includes f g e) (x₀ : X)
    (hr : (bitMatrix g).rank ≤ (bitMatrix (bundle s q f)).rank + a) (j : Fin s) :
    Nonempty (Model (fun p z => g (j,p) z) a) := by
  have hm : (bitMatrix g).submatrix id e = bitMatrix (bundle s q f) := by ext; simp [he _ _]
  have ho (v) : (bitMatrix g).col (e v) = (bitMatrix (bundle s q f)).col v :=
    congrArg (fun M => M.col v) hm
  have h := excess (bitMatrix g) e (cross s q x₀) (fun v => by rw [ho]; exact vanish _ _ _)
  rw [hm] at h
  have hh : (answers (bitMatrix g) (cross s q x₀)).rank ≤ a := by omega
  obtain ⟨b,hb,C,V,hV,hg⟩ := remove_response g _ hh
  refine ⟨⟨x₀,b,hb,fun p => C (j,p),fun z => component x₀ j (V z),
    fun z => component_zero _ _ _,?_⟩⟩
  intro x y hx z
  rw [← integrate (hV z) j x,← integrate (hV z) j y,sub_left_inj]
  exact hg (j,x) (j,y) hx z

end LogRank.Fibre
