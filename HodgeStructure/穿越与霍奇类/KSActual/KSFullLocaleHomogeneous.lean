import KSFullLocaleProject

namespace KSLocale
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (both labels)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {J : Type}

open KSKoszul (D product)
open KSSlot (position)

theorem oneD (i : ℤ) (q : ℂ × ℂ) (x : Box M) :
    D q (one (i-1) x)=one i (D q x) := by
  funext j
  fin_cases j <;> norm_num [one,D,position,eq_sub_iff_add_eq] <;> split_ifs <;> first | omega | simp_all

set_option maxHeartbeats 800000 in
theorem twoD (i : ℤ) (q r : ℂ × ℂ) (x : Both M) :
    product q r (two (i-1) x)=two i (product q r x) := by
  funext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [two,product,D,position,eq_sub_iff_add_eq,Matrix.vecHead,Matrix.vecTail,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.sub_apply] <;>
    split_ifs <;> first | rfl | omega | simp_all

variable (q : Axes) (p : V) (i : ℤ)
theorem singleMove [FiniteDimensional ℂ M] (b : Bool) {x : V → Period → Box M}
    (h : existsAt p x)
    (w : ∀ᶠ z in 𝓝 p, ∀ j, KSDeflate.onePlain b M (q.f z) j (x z j)=0)
    (t : ∀ᶠ z in 𝓝 p, ∀ j ∈ labels (q.f z) b, x z j 3=0)
    (g : ∀ᶠ z in 𝓝 p, ∀ j, x z j ∈ KSSlot.single M i) :
    ∃ y, existsAt p y ∧
      (∀ᶠ z in 𝓝 p, ∀ j, y z j ∈ KSSlot.single M (i-1)) ∧
      ∀ᶠ z in 𝓝 p, ∀ j, KSDeflate.onePlain b M (q.f z) j (y z j)=x z j := by
  obtain ⟨y,u,v⟩ := single q p b h w t
  refine ⟨fun z j => one (i-1) (y z j),?_,Eventually.of_forall (fun _ _ => oneIn _ _),?_⟩
  · filter_upwards [u] with z f j
    exact oneBand _ (f j)
  filter_upwards [v,g] with z e f j
  exact (oneD i (KSBlock.residual (q.f z) b j) _).trans
    ((congrArg (one i) (e j)).trans (oneSelf (f j)))

theorem pairMove {x : V → Γ → Both ℂ}
    (h : existsAt p x)
    (w : ∀ᶠ z in 𝓝 p, ∀ j, KSDeflate.doublePlain (q.f z) j (x z j)=0)
    (t : ∀ᶠ z in 𝓝 p, ∀ j ∈ both (q.f z), x z j 3 3=0)
    (g : ∀ᶠ z in 𝓝 p, ∀ j, x z j ∈ KSSlot.paired ℂ i) :
    ∃ y, existsAt p y ∧
      (∀ᶠ z in 𝓝 p, ∀ j, y z j ∈ KSSlot.paired ℂ (i-1)) ∧
      ∀ᶠ z in 𝓝 p, ∀ j, KSDeflate.doublePlain (q.f z) j (y z j)=x z j := by
  obtain ⟨y,u,v⟩ := pair q p h w t
  refine ⟨fun z j => two (i-1) (y z j),?_,Eventually.of_forall (fun _ _ => twoIn _ _),?_⟩
  · filter_upwards [u] with z f j
    exact twoBand _ (f j)
  filter_upwards [v,g] with z e f j
  exact (twoD i (KSSingle.coords false (KSPlane.reset j (q.f z)))
    (KSSingle.coords true (KSPlane.reset j (q.f z))) _).trans
    ((congrArg (two i) (e j)).trans (twoSelf (f j)))

end
end KSLocale