import DyadJoint

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop}

theorem oneRow [DecidableEq ι] (x : ι → ℕ → G) (i : ι) (n : ℕ) :
    row x n (fun j => if j=i then 1 else 0) = x i n := by
  unfold row
  simp [ite_smul]

theorem realizeAll [Nonempty ι] [IsDivisibleBy H ℕ] (h : Test P x) (g : Live P y) :
    ∃ f : G →+ H, ∀ i n, f (x i n) = y i n := by
  classical
  obtain ⟨f,hf⟩ := (Module.Baer.of_isDivisibleBy H).extension_property_addMonoidHom
    (joint_domain h g).subtype (joint_domain h g).subtype_injective (joint_graphMap h g)
  refine ⟨f,fun i n => ?_⟩
  have v : Joint x y (x i n) (y i n) :=
    ⟨n,(fun j => if j=i then 1 else 0),(oneRow x i n).symm,(oneRow y i n).symm⟩
  let a : joint_domain h g := ⟨x i n,y i n,v⟩
  change (f.comp (joint_domain h g).subtype) a = _
  rw [hf]
  exact joint_uniqueValue h g (Classical.choose_spec a.property) v

theorem joint_iff [Nonempty ι] [IsDivisibleBy H ℕ] (h : Test P x) :
    Live P y ↔ ∃ f : G →+ H, ∀ i n, f (x i n) = y i n := by
  refine ⟨realizeAll h,?_⟩
  rintro ⟨f,hf⟩
  constructor
  · intro i
    rw [←funext (hf i)]
    exact signal (h.live.1 _) f
  · intro hp n
    simp_rw [←hf]
    rw [←map_sum,h.live.2 hp n,map_zero]

theorem jointSignal [Nonempty ι] (h : Test P x) (y : ι → ℕ → Phase)
    (hy : ∀ i, Chain (y i)) :
    (∃ f : G →+ Phase, ∀ i n, f (x i n) = y i n) ↔ (P → ∀ n, ∑ i, y i n = 0) := by
  rw [←joint_iff h]
  exact and_iff_right hy

end Dyad
