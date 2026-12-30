import RelayPowers

open Module LinearMap
noncomputable section
namespace Relay

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {B : Form K V} {P : End K V} {A : Submodule K (End K V)}


def leftOp (P : End K V) : End K (End K V) where
  toFun u := P*u
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

def positive (P : End K V) := (powers P).map (leftOp P)

theorem advance (P : End K V) : ∀ t ∈ positive P,
    leftOp P t ∈ positive P := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨P*u,times P _ hu,rfl⟩

theorem full_rank (self : ∀ x y, B.b x (P y) = B.b (P x) y) :
    Function.Injective ((leftOp P).restrict (advance P)) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  obtain ⟨u,_,h⟩ := v.property
  have a : leftOp P (v : End K V) = 0 :=
    congrArg (fun t : positive P => (t : End K V)) (mem_ker.mp hv)
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply no_kernel self
  · exact ⟨u x, congrArg (fun w : End K V => w x) h⟩
  · exact congrArg (fun w : End K V => w x) a

theorem common [FiniteDimensional K V]
    (self : ∀ x y, B.b x (P y) = B.b (P x) y) :
    ∃ u ∈ powers P, ∀ x, u (P (P x)) = P x := by
  have one : P ∈ positive P := ⟨1,has_one P,mul_one _⟩
  have onto := LinearMap.surjective_of_injective (full_rank self)
  obtain ⟨v,h⟩ := onto ⟨P,one⟩
  obtain ⟨u,hu,r⟩ := v.property
  refine ⟨u,hu,fun x => ?_⟩
  have t : leftOp P (v : End K V) = P :=
    congrArg (fun z : positive P => (z : End K V)) h
  rw [← r] at t
  rw [← swap P u hu,← swap P u hu]
  exact congrArg (fun z : End K V => z x) t

end Relay
end
