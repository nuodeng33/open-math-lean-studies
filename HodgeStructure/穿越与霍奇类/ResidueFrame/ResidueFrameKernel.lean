import ResidueFrameSeries

namespace ResidueFrame

variable {V : Type*} [AddCommGroup V] {N b f : Op V} {e : ℕ}

theorem on_act (f : Op V) : onFront f (act f) := by
  constructor
  · intro x
    ext i
    cases i with
    | zero => exact f.map_zero
    | succ i => rfl
  · intro x; rfl

theorem comp_act (hc : ∀ x, N (f x)=f (N x)) (e : ℕ) :
    compatible N e (act f) f f := by
  refine ⟨on_act f,?_,fun x => eval_natural N f e x hc⟩
  intro x
  have h : act f (shift x)=shift (act f x) := (on_act f).1 x
  change shift (act f x) - (fun i => N (f (x i))) =
    act f (shift x - fun i => N (x i))
  rw [map_sub,h]
  exact congrArg (shift (act f x) - ·) (funext fun i => hc (x i))

theorem comp_s (h : Killed N e) :
    compatible N e s 0 N := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,?_,fun x => eval_shift h x⟩
  intro x
  change shift (shift x) - (fun i => N (shift x i)) =
    shift (shift x - fun i => N (x i))
  rw [shift_sub]
  exact congrArg (shift (shift x) - ·) ((on_act N).1 x)

theorem comp_twist (h : Killed N e) (hc : ∀ x, N (f x)=f (N x))
    (hb : ∀ x, N (b x)=b (N x)) :
    compatible N e (act f-s*act b) f (f-N*b) := by
  have a := comp_sub (comp_act hc e) (comp_mul (comp_s h) (comp_act hb e))
  rwa [zero_mul,sub_zero] at a

theorem comp_twists (h : Killed N e) (hc : ∀ x, N (f x)=f (N x))
    (l : List (Op V)) (hl : ∀ b ∈ l, ∀ x, N (b x)=b (N x)) :
    compatible N e (l.map (fun b => act f-s*act b)).prod
      (f^l.length) (l.map (fun b => f-N*b)).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.length_nil,pow_zero]
    exact comp_id _ _
  | cons b l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact comp_mul (comp_twist h hc (hl b (by simp))) (ih (fun d hd => hl d (by simp [hd])))

end ResidueFrame
