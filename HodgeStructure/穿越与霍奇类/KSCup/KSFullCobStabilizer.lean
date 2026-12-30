import KSFullCobSame

namespace KSCob
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
open KSSeed
open KSDeck (Γ V)
open KSSingle (mark coords)

theorem shiftValue (a : Δ) (z : V) (b : Bool) :
    coords b (KSPlane.shift a z) = coords b z + displacement (mark b a) := by
  cases b <;> rfl

theorem normal (b : Bool) (z : V) :
    KSReframe.normal b z ↔ coords b z=0 := by
  rw [KSUnary.locus]
  exact ⟨fun h => Prod.ext h.1 h.2,fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩

theorem fixes (b : Bool) (a : Δ) (z : V) :
    coords b (KSPlane.shift a z) = coords b z ↔ mark b a = 0 := by
  rw [shiftValue,add_eq_left]
  exact ⟨fun h => displacementInjective
      (h.trans (show displacement 0 = 0 from map_zero KSDeck.holonomy).symm),
    fun e => e ▸ (show displacement 0 = 0 from map_zero KSDeck.holonomy)⟩

theorem torsor (k : Fin 6) (b : Bool) (x y : V)
    (p : KSReframe.normal b x) (q : KSReframe.normal b y) :
    KSDeck.planeMap k x = KSDeck.planeMap k y ↔
       ∃! a : Δ, mark b a = 0 ∧ KSPlane.shift a x = y := by
  rw [KSPlane.torsor]
  constructor
  · rintro ⟨a,e,h⟩
    have c := (fixes b a x).mp (by rw [e,(normal _ _).mp p,(normal _ _).mp q])
    exact ⟨a,⟨c,e⟩,fun u t => h u t.2⟩
  rintro ⟨a,⟨_,e⟩,_⟩
  exact ⟨a,e,fun u t => KSPlane.unique _ _ _ (t.trans e.symm)⟩

theorem all :
    (∀ b k, KSDeck.planeMap k '' {x | KSReframe.normal b x} =
       {y | KSReframe.simple k b y}) ∧
    (∀ k b x y, KSReframe.normal b x → KSReframe.normal b y →
      (KSDeck.planeMap k x = KSDeck.planeMap k y ↔
       ∃! a : Δ, mark b a = 0 ∧ KSPlane.shift a x = y)) ∧
    (∃ B : KSReceipt.Tables, KSReceipt.proofFor B) ∧
    (∀ B : KSReceipt.Tables, KSReceipt.proofFor B ∧ ∀ j, survives (B j)) ∧
    (∀ B P : KSReceipt.Tables, ∀ j, differsByBoundary (B j) (P j)) :=
  ⟨fun b k => KSReframe.singles k b,torsor,KSReceipt.complete.2.2.1,
    fun B => ⟨KSReceipt.independent B,fun j => nonzero (B j)⟩,
    fun B P j => congruent (B j) (P j)⟩

end
end KSCob