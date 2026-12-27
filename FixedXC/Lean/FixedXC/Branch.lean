module

public import FixedXC.Choice
public import FixedXC.Parameters

/-! A single hash is chosen before passing a test to the next level.
Different transmitting children consequently occupy disjoint regions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

open PolygonXC.Share

variable {X S : Type} {r t k b h m z : ℕ} {K : ℝ}
  {U V : Fin t → Row r} {A : Fin t → X → Row r}

def Separates (H : Fin m → Fin t → Fin z) (h : ℕ) :=
  ∀ T : Finset (Fin t), T.card ≤ h → ∃ a, Set.InjOn (H a) T

theorem Conditions.combine [Fintype X] [Nonempty X] (hc : Conditions U V A K h b)
    (hr : 0 < r) (ht : 0 < t) (L : Layout X S k) {H : Fin m → Fin t → Fin z}
    (hh : Separates H h) (P : Fin t × X → Row h)
    (coord : ∀ c : Row h, ∃ w : Row r, ∀ i x, eval (P (i,x)) c = eval (A i x) w)
    (child : ∀ i, Plan L b (fun x => P (i,x))) :
    Plan (next L H h) (rate t h * b) P := by
  classical
  unfold Plan at child
  choose T hT using child
  obtain ⟨D,hD⟩ := hc.tables hr L T
  let tiles (s : Branch m z h × S) := D s.1.2 s.2
  refine ⟨tiles,fun c hn => ?_⟩
  choose sel hsel hrun using fun i => hT i c (fun x => hn (i,x))
  obtain ⟨w,hw⟩ := coord c
  have eq : (fun x => eval (P x) c) = total A w := funext fun x => hw x.1 x.2
  have hh' (i x) : 0 ≤ eval (A i x) w := (hn (i,x)).trans_eq (hw i x)
  obtain ⟨p,q,hp,hq,hle,hcard⟩ := hc.g.majors hc.hk hr w
  let B := Finset.univ.filter (fun i => p i < q i)
  obtain ⟨a,ha⟩ := hh B (hcard.trans hc.hr)
  have stable (i) (hi : i ∉ B) : Steady (U i) (V i) w := by
    have he := (hle i).eq_or_lt.resolve_right
      (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    exact ⟨p i,hp i,by rw [he]; exact hq i⟩
  let color (l : Fin z) (i) := H a i = l
  have localize (l : Fin z) : ∃ (d : Fin h × Fin h) (u : X → S), Partition L u ∧
      ∀ x, (D d (u x)).serves (L.tag ∘ Prod.snd)
        (region (color l) (L.inside (u x))) (total A w) := by
    by_cases hit : ∃ i ∈ B, color l i
    · obtain ⟨i,hi,hc'⟩ := hit
      refine ⟨(Fin.castLE hc.hr (p i),Fin.castLE hc.hr (q i)),sel i,hsel i,fun x => ?_⟩
      have act : p i < q i := (Finset.mem_filter.mp hi).2
      have hsteady (j) (hj : color l j) (hne : j ≠ i) : Steady (U j) (V j) w :=
        stable j fun he => hne (ha he hi (hj.trans hc'.symm))
      apply (hD (p i) (q i) (sel i x)).1 act i w _ (hp i) (hq i) hsteady hh'
      simpa only [hw] using hrun i x
    · let i₀ : Fin t := ⟨0,ht⟩
      let s₀ : Fin r := ⟨0,hr⟩
      refine ⟨(Fin.castLE hc.hr s₀,Fin.castLE hc.hr s₀),sel i₀,hsel i₀,fun x => ?_⟩
      exact (hD s₀ s₀ _).2 rfl w _ (fun j hj => stable j fun h => hit ⟨j,h,hj⟩) hh'
  choose d u hu hval using localize
  refine ⟨_,partition_next L H a d u hu,fun x => ?_⟩
  rw [eq]
  exact hval (H a x.1) x.2

theorem combine [Fintype X] [Nonempty X] (g : Guarded U V A (jump h : ℝ))
    (hr : r ≤ h) (hb : 1 ≤ b) (ht : 0 < t) (hd : 0 < h)
    (L : Layout X S k) {H : Fin m → Fin t → Fin z} (hh : Separates H h)
    (P : Fin t × X → Row h)
    (coord : ∀ c : Row h, ∃ w : Row r, ∀ i x, eval (P (i,x)) c = eval (A i x) w)
    (child : ∀ i, Plan L b (fun x => P (i,x))) :
    Plan (next L H h) (rate t h * b) P := by
  by_cases he : 0 < r
  · have hle : (r:ℝ) ≤ h := by exact_mod_cast hr
    have hs : 2*(r:ℝ) ≤ jump h := by
      unfold jump
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) h]
    have hc : Conditions U V A (jump h : ℝ) h b :=
      ⟨g,jump_gt _,by linarith only [jump_large h,hle],hs,hr,hb⟩
    exact hc.combine he ht L hh P coord child
  have hzero : r = 0 := Nat.eq_zero_of_not_pos he
  subst r
  obtain ⟨a,_⟩ := hh ∅ (by simp)
  let h₀ : Fin h := ⟨0,hd⟩
  obtain ⟨_,hD⟩ := child ⟨0,ht⟩
  obtain ⟨sel,hsel,_⟩ := hD 0 (by simp [eval])
  refine ⟨fun _ => Tile.empty _ _,fun c _ => ?_⟩
  obtain ⟨w,hw⟩ := coord c
  refine ⟨_,partition_next L H a (fun _ => (h₀,h₀)) (fun _ => sel) (fun _ => hsel),fun _ =>
    ⟨0,fun _ => le_rfl,On.zero _ ?_⟩⟩
  rintro ⟨i,x⟩ _
  dsimp only
  rw [hw]
  simp [eval]

end FixedXC.Power
