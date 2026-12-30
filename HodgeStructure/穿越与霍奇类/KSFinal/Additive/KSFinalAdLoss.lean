import KSFinalAdExistence

namespace KSFinal
noncomputable section
namespace AdditiveCost
open scoped Classical
variable {G : Type} [AddCommGroup G]

variable {C : G→ℝ→Prop} {ι : Type} (x : ι→G) (b : ι→ℝ)

def supports (C : G→ℝ→Prop) (x : ι→G) (b : ι→ℝ) (ε : ℝ) :=
  ∃ p : G →+ ℝ, lower C p ∧ ∀ i, b i≤p (x i)+ε

theorem shifted (ε : ℝ) (I : Multiset ι) :
    returns (fun i => b i-ε) I=returns b I-I.card*ε := by
  induction I using Multiset.induction_on with
  | empty => simp [returns]
  | @cons i I ih =>
    rw [Multiset.card_cons,← Multiset.singleton_add,returns_add,returns_add,ih]
    simp only [returns,Multiset.map_singleton,Multiset.sum_singleton,Nat.cast_add,Nat.cast_one]
    ring

theorem loss (h : System C) (ε : ℝ) :
    supports C x b ε ↔ ∀ I : Multiset ι, ∀ c, C (requests x I) c →
      returns b I-c≤I.card*ε := by
  have he : supports C x b ε ↔ funded C x (fun i => b i-ε) := by
    simp only [supports,funded,sub_le_iff_le_add]
  rw [he,certificate h,sound]
  refine forall_congr' fun I => forall_congr' fun c => forall_congr' fun _ => ?_
  rw [shifted]
  constructor <;> intro he <;> linarith

def rates (C : G→ℝ→Prop) (x : ι→G) (b : ι→ℝ) :=
  {r : ℝ | ∃ I : Multiset ι, 0<I.card ∧ ∃ c, C (requests x I) c ∧
    r=(returns b I-c)/I.card}

theorem rates_nonempty [Nonempty ι] (h : System C) :
    (rates C x b).Nonempty := by
  let i := Classical.arbitrary ι
  obtain ⟨c,hc⟩ := h.full (requests x {i})
  exact ⟨_,{i},by simp,c,hc,rfl⟩

theorem rates_bound (h : System C) {ε : ℝ} (hp : supports C x b ε) :
    ∀ r∈rates C x b, r≤ε := by
  rintro _ ⟨I,hi,c,hc,rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hi),mul_comm ε]
  exact (loss x b h ε).mp hp I c hc

end AdditiveCost
end
end KSFinal
