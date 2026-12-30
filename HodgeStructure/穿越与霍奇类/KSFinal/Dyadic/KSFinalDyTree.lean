import KSFinalDyErase

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

variable {m h d : ℕ} {s c : ℤ} {P : ℤ[X]}

variable {J : Type} [Fintype J]

abbrev Tree (J : Type) (d : ℕ) := Mark d → J → ℤ[X]

def charge (W : J→ℤ[X]) (v : J→ℤ[X]) := ∑ j, W j*v j

def gather (W : J→ℤ[X]) : Tree J d →ₗ[ℤ] Row d where
  toFun T i := charge W (T i)
  map_add' T U := by
    funext i
    simp only [charge,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' z T := by
    funext i
    simp only [charge,Pi.smul_apply,mul_smul_comm,Finset.smul_sum,RingHom.id_apply]

theorem gather_eval (W : J→ℤ[X]) (T : Tree J d) (i : Mark d) :
    gather W T i=charge W (T i) := rfl

variable (W : J→ℤ[X])

def legal (P : ℤ[X]) (s : ℤ) (m : ℕ) (c : ℤ) (T : Tree J d) : Prop :=
  P ∣ familyScore s m c (gather W T)

def proper (P : ℤ[X]) (s : ℤ) (m : ℕ) (c : ℤ) (T : Tree J d) : Prop :=
  legal W P s m c T ∧ ∃ i, T i=0

def available (P : ℤ[X]) (s : ℤ) (m d : ℕ) (c : ℤ) :=
  Submodule.span ℤ {T : Tree J d | proper W P s m c T}

def screenAt (m d : ℕ) (s : ℤ) : Submodule ℤ (Tree J d) where
  carrier := {T | (m:ℤ) ∣ (gather W T none).eval s}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (m:ℤ) ∣ (gather W (a+b) none).eval s
    rw [map_add,Pi.add_apply,eval_add]
    exact dvd_add ha hb
  smul_mem' := by
    intro r a ha
    change (m:ℤ) ∣ (gather W (r • a) none).eval s
    rw [map_smul,Pi.smul_apply,eval_smul,smul_eq_mul]
    exact dvd_mul_of_dvd_right ha _

theorem proper_read (hm : 0<m) (hh : hidden m d (taylor (center s m c) P))
    {T : Tree J d} (ht : proper W P s m c T) : T∈screenAt W m d s := by
  obtain ⟨h,i,hi⟩ := ht
  have hz : gather W T i=0 := by simp [gather_eval,hi,charge]
  change (m:ℤ) ∣ (gather W T none).eval s
  cases i with
  | none => simp [hz]
  | some i =>
    have he := sync hm hh (T:=gather W T) h i
    rwa [hz,eval_zero,zero_sub,dvd_neg] at he

theorem available_le (hm : 0<m) (hh : hidden m d (taylor (center s m c) P)) :
    available W P s m d c ≤ screenAt W m d s :=
  Submodule.span_le.mpr fun _ h => proper_read W hm hh h

theorem family_sub (T U : Row d) :
    familyScore s m c (T-U) = familyScore s m c T-familyScore s m c U := by
  simp only [familyScore,Pi.sub_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem legal_sub {T U : Tree J d} (h : legal W P s m c T) (k : legal W P s m c U) :
    legal W P s m c (T-U) := by
  rw [legal,map_sub,family_sub]
  exact dvd_sub h k

theorem flat_legal (v : J→ℤ[X]) :
    legal (d:=d) W P s m c (fun _ => v) := by
  simp [legal,familyScore,gather_eval]

end Dyadic
end
end KSFinal
