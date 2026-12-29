import DyadGraph

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {x : ℕ → G} {y : ℕ → H}

theorem propagate [IsDivisibleBy H ℕ] (hx : Chain x) (hy : Chain y)
    (h : x 0 ≠ 0) : ∃ f : G →+ H, ∀ n, f (x n) = y n := by
  obtain ⟨f,hf⟩ := (Module.Baer.of_isDivisibleBy H).extension_property_addMonoidHom
    (domain hx hy).subtype (domain hx hy).subtype_injective (graphMap hx hy h)
  refine ⟨f,fun n => ?_⟩
  have v : Link x y (x n) (y n) := ⟨n,1,by rw [one_smul],by rw [one_smul]⟩
  let a : domain hx hy := ⟨x n,y n,v⟩
  change (f.comp (domain hx hy).subtype) a = _
  rw [hf]
  exact uniqueValue hx hy h (Classical.choose_spec a.property) v

theorem all_directions (hx : Chain x) (h : x 0 ≠ 0) :
    ∀ y : ℕ → Phase, Chain y ↔ ∃ f : G →+ Phase, ∀ n, f (x n) = y n := by
  intro y
  constructor
  · exact fun hy => propagate hx hy h
  · rintro ⟨f,e⟩
    rw [← funext e]
    exact signal hx f

theorem initial (hx : Chain x) :
    x 0 ≠ 0 ↔ ∃ f : G →+ Phase, f (x 0) = half := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h
    refine ⟨(show G →+ Phase from c),?_⟩
    exact (onlyHalf _ (signal hx c).first).resolve_left hc
  · rintro ⟨f,e⟩ h
    exact half_ne (e.symm.trans (by rw [h,map_zero]))

theorem first_two (hx : Chain x) (f : G →+ Phase) :
    f (x 0) = 0 ∨ f (x 0) = half := onlyHalf _ (signal hx f).first

end Dyad
