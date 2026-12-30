import KSFullBundle

namespace KSTorus
open KSClifford KSFull KSEnergy
open scoped Matrix
noncomputable section

theorem nonemptyQuartic {q : T C → Tensor ℝ C} {s : ℝ} (h : represents q s) (e : s ≠ 0) :
    ¬represents q 0 := fun r => e (uniqueScalar h r)

namespace ConnectionFamily
variable {L : T C → Type*} [∀ x, Fintype (L x)] {Cnn A E V : Type*}
    [Ring A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : ConnectionFamily L Cnn A E V) {s : ℚ} {c : Cnn}

def Output (s : ℚ) (d : ℚ) (x y : Fin 8 → ℝ)
    (hx : vDot ℝ d x x = 1) (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0) :=
  ∃ w u v n, ∃ e : polarLink d x y w u v n,
    actualTransfer (origin x y hx hy h) (endMark u v e.1.1) w ∧
    ∃ a Z, Isogeny (origin x y hx hy h) (endMark u v e.1.1) Z ∧
    ∃ r G' B', Returned (origin x y hx hy h) (G.field a) s Z r G' B' ∧
      s*r ≠ 0 ∧ ¬represents
        (curv (L:=fun t => L (induce Z t)) (transported (G.field a) Z)) 0

attribute [local irreducible] KSEnergy.faithful KSEnergy.metricPositive

theorem fromMarked {d : ℚ} {x y : Fin 8 → ℝ} (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0)
    {w : FourWord} {u v b : VR} {n : VQ} (e : polarLink d x y w u v n)
    (witness : represents (curv (G.field c)) (s:ℝ)) (hs : s ≠ 0) (a : Cnn)
    (sol : (G.gauge witness).endpoint u v b a) :
    G.Output s d x y hx hy h := by
  have link := realize hx hy h e
  obtain ⟨hf,hg,_,hm,_⟩ := sol
  have z := G.same witness a
  obtain ⟨Z,i,r,H,B,p⟩ :=
    moveBack (F:=G.field a) (L:=L) (s:=s) link hg.2 hg.1 ((fibre ℝ).matched hf) (G.skew a) hm z
  have nz := mul_ne_zero hs p.1.ne'
  exact ⟨w,u,v,n,e,link,a,Z,i,r,H,B,p,nz,
    nonemptyQuartic p.2.2.2.2.2.2.1 (by exact_mod_cast nz)⟩

variable [CompleteSpace E] [CompleteSpace V]

theorem initialToAll {t : ℝ} (ht : 0 < alpha t)
    (f : (fibre ℝ).frame cp cq (axisNormal t)) (v : (fibre ℝ).valid cp cq (axisNormal t))
    (witness : represents (curv (G.field c)) (s:ℝ)) (hs : s ≠ 0)
    (init : (G.gauge witness).startingData (epsilon t) c)
    (an : (G.gauge witness).Analysis c cp cq (axisNormal t))
    {d : ℚ} (hd : 0 < d) (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0) :
    G.Output s d x y hx hy h := by
  obtain ⟨w,u,v,n,b,a,e,p⟩ := (G.gauge witness).marked ht f v init an hd x y hx hy h
  exact G.fromMarked hx hy h e witness hs a p

/-- Every initial member at one sufficiently small tilt satisfying
the displayed analytic conditions supplies representatives at all
original marked periods. The hypotheses contain no prescribed curvature averages,
no solved neighborhood, and no isogeny. -/
theorem transferAll (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < alpha t ∧ 0 < epsilon t ∧ epsilon t < δ ∧
    ∀ (c : Cnn) (s : ℚ), s ≠ 0 →
    ∀ witness : represents (curv (G.field c)) (s:ℝ),
    (G.gauge witness).startingData (epsilon t) c →
    (G.gauge witness).Analysis c cp cq (axisNormal t) →
    ∀ d : ℚ, 0 < d → ∀ (x y : Fin 8 → ℝ)
      (hx : vDot ℝ d x x = 1) (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0),
        G.Output s d x y hx hy h := by
  obtain ⟨t,ht,e,k,f,v⟩ := goodParameter δ hδ
  exact ⟨t,ht,e,k,fun _ _ hs witness init an _ hd =>
     G.initialToAll ht f v witness hs init an hd⟩

end ConnectionFamily
end
end KSTorus
