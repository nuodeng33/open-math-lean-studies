import UniformDepth
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Closure

namespace StableFill
open Set
variable {L : ℕ → ℕ → Prop} {Y : Type*} [TopologicalSpace Y]

def seen (L : ℕ → ℕ → Prop) (f : ℕ → Y) (y : Y) :=
  ∀ n, y ∈ closure (f '' {r | L n r})
def escape (f : ℕ → Y) (y : Y) :=
  ∀ m, y ∈ closure (f '' {r | m ≤ r})

theorem tail_seen (ht : Reaches L) {f : ℕ → Y} {y : Y} (h : escape f y) : seen L f y := by
  intro n
  obtain ⟨m,hm⟩ := ht n
  exact closure_mono (image_mono (show {r | m ≤ r} ⊆ {r | L n r} from fun r hr => hm r hr)) (h m)

theorem observed [T1Space Y] (h : Decreases L) (ht : Reaches L)
    (f : ℕ → Y) (y : Y) :
    seen L f y ↔ (∃ r, Permanent L r ∧ f r=y) ∨ escape f y := by
  constructor
  · intro hs
    by_cases he : escape f y
    · exact Or.inr he
    unfold escape at he
    obtain ⟨m,hm⟩ := not_forall.mp he
    obtain ⟨n,hn⟩ := stop_small (L:=L) h m
    let t := {r : ℕ | r<m ∧ Permanent L r}
    have hf : t.Finite := (finite_lt_nat m).subset (fun _ hu => hu.1)
    have hi : f '' {r | L n r} ⊆ (f '' t) ∪ (f '' {r | m ≤ r}) := by
      rintro _ ⟨r,hr,rfl⟩
      rcases lt_or_ge r m with hl|hl
      · exact Or.inl ⟨r,⟨hl,hn r hl hr⟩,rfl⟩
      exact Or.inr ⟨r,hl,rfl⟩
    have hu := closure_mono hi (hs n)
    rw [closure_union,(hf.image f).isClosed.closure_eq] at hu
    obtain ⟨r,hr,hy⟩ := hu.resolve_right hm
    exact Or.inl ⟨r,hr.2,hy⟩
  · rintro (⟨r,hr,rfl⟩|ha)
    · exact fun n => subset_closure ⟨r,hr n,rfl⟩
    · exact tail_seen ht ha

end StableFill
