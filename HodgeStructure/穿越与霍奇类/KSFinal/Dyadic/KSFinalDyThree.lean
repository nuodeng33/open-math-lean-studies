import KSFinalDyTree

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

variable {m h d : ℕ} {s c : ℤ} {P : ℤ[X]}

variable {J : Type} [Fintype J] [DecidableEq J]
    (W : J→ℤ[X]) (j : J) (hw : W j=1)

def plant (j : J) (b : ℤ[X]) : J→ℤ[X] := fun k => if k=j then b else 0

def place (j : J) (V : Row d) : Tree J d := fun i => plant j (V i)

def graft (j : J) (U : Row d) (v : J→ℤ[X]) : Tree J d
  | none => v
  | some i => plant j (U (some i))

omit [Fintype J] in
theorem plant_zero (j : J) : plant j 0=0 := by ext;simp [plant]

include hw

theorem charge_plant (b : ℤ[X]) : charge W (plant j b)=b := by
  simp [charge,plant,hw]

theorem gather_place (V : Row d) : gather W (place j V)=V :=
  funext fun _ => charge_plant W j hw _

theorem gather_graft (T : Tree J d) (U V : Row d)
    (he : U none + V none = gather W T none) :
    gather W (graft j U (T none-plant j (V none)))=U := by
  funext i
  cases i with
  | none =>
    change gather W (T-place j V) none=U none
    rw [map_sub,gather_place W j hw,Pi.sub_apply,← he,add_sub_cancel_right]
  | some i =>
    exact charge_plant W j hw _

theorem three_tree (hd : 0<d) {T : Tree J d} (ht : legal W P s m c T)
    (hr : (m:ℤ) ∣ (gather W T none).eval s) :
    ∃ U V R : Tree J d,
      proper W P s m c U ∧ proper W P s m c V ∧ proper W P s m c R ∧ T=U+V+R := by
  obtain ⟨p,q,i,k,hp,hq,hi,hk,he⟩ := vanish_split s c hd hr
  let U := graft j p (T none-plant j (q none))
  let V := place j q
  have hu : proper W P s m c U := by
    refine ⟨?_,some i,?_⟩
    · rw [legal,show gather W U=p from gather_graft W j hw T p q he,hp]
      exact dvd_zero _
    change plant j (p (some i))=0
    rw [hi,plant_zero]
  have hv : proper W P s m c V := by
    refine ⟨?_,some k,?_⟩
    · rw [legal,show gather W V=q from gather_place W j hw q,hq]
      exact dvd_zero _
    change plant j (q (some k))=0
    rw [hk,plant_zero]
  refine ⟨U,V,T-U-V,hu,hv,⟨legal_sub W (legal_sub W ht hu.1) hv.1,none,?_⟩,?_⟩
  · change T none-(T none-plant j (q none))-plant j (q none)=0
    abel
  abel

theorem screen_iff (hm : 0<m) (hd : 0<d)
    (hh : hidden m d (taylor (center s m c) P))
    {T : Tree J d} (ht : legal W P s m c T) :
    T∈available W P s m d c ↔ (m:ℤ) ∣ (gather W T none).eval s := by
  refine ⟨fun h => available_le W hm hh h,?_⟩
  intro hr
  obtain ⟨U,V,R,hu,hv,hz,he⟩ := three_tree W j hw hd ht hr
  have hs : ∀ X : Tree J d, proper W P s m c X → X∈available W P s m d c :=
    fun _ h => Submodule.subset_span h
  rw [he]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hs _ hu) (hs _ hv)) (hs _ hz)

end Dyadic
end
end KSFinal
