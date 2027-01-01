import EllipticGateMinimum
open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I H T B : Type} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  (s : System ℂ H I) (π : H →ₗ[ℂ] T) (m : B → Set I)

abbrev Covectors (I : Type) := {a : I → ℂ // a ≠ 0}

def hits (a : Covectors I) : Set I := {i | a.val i = 0}

theorem hyper_closed : closedHits (hits (I := I)) := by
  intro i
  exact isClosed_eq ((continuous_apply i).comp continuous_subtypeVal) continuous_const

def except (i : I) : Set I := {j | j ≠ i}

theorem missed (a : Covectors I) : ∃ i, hits a ⊆ except i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp a.property
  exact ⟨i,fun j hj e => hi <| by subst j; exact hj⟩

theorem reached (i : I) : ∃ a : Covectors I, hits a = except i := by
  classical
  let a : I → ℂ := fun j => if j = i then 1 else 0
  have ha : a ≠ 0 := by
    intro h
    have := congrFun h i
    simp [a] at this
  refine ⟨⟨a,ha⟩,?_⟩
  ext j
  by_cases hj : j = i <;> simp [hits,except,a,hj]

structure Omits : Prop where
  absent : ∀ a, ∃ i, m a ⊆ except i
  enough : ∀ i, ∃ a, m a = except i

theorem hyper_omits : Omits (hits (I := I)) := ⟨missed,reached⟩

theorem always_extend (ho : Omits m) : extensions m := by
  intro a b hab
  obtain ⟨i,hib,hia⟩ := Set.exists_of_ssubset hab
  obtain ⟨j,hj⟩ := ho.absent b
  obtain ⟨c,hc⟩ := ho.enough i
  refine ⟨c,?_,?_⟩ <;> rw [hc]
  · intro k hk e
    exact hia (e ▸ hk)
  · exact fun h => hj (h (show j ∈ except i from (hj hib).symm)) rfl

end EllipticGate
