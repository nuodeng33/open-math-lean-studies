import Mathlib.Tactic
namespace ChapterSixVolume
noncomputable section

/-- Exactly the six signed middle intervals from the original caps-50.json. -/
def sixCentralIntervals : Array (ℤ×ℤ):=
  #[(-3249,-1625),(-1625,0),(0,1624),(1624,2436),(2436,2842),(2842,3249)]
def sixCentralContains (i:Fin 6) (q:ℝ):Prop:=
  ((sixCentralIntervals.getD i.val (0,0)).1:ℝ)≤q ∧
    q≤((sixCentralIntervals.getD i.val (0,0)).2:ℝ)

theorem sixCentralIntervals_cover (q:ℝ) (hl:-3249≤q) (hh:q≤3249):
    ∃ i:Fin 6,sixCentralContains i q:=by
  by_cases h0:q≤-1625
  · refine ⟨0,?_⟩
    norm_num [sixCentralContains,sixCentralIntervals]
    exact ⟨hl,h0⟩
  · by_cases h1:q≤0
    · refine ⟨1,?_⟩
      norm_num [sixCentralContains,sixCentralIntervals]
      exact ⟨by linarith,h1⟩
    · by_cases h2:q≤1624
      · refine ⟨2,?_⟩
        norm_num [sixCentralContains,sixCentralIntervals]
        exact ⟨by linarith,h2⟩
      · by_cases h3:q≤2436
        · refine ⟨3,?_⟩
          norm_num [sixCentralContains,sixCentralIntervals]
          exact ⟨by linarith,h3⟩
        · by_cases h4:q≤2842
          · refine ⟨4,?_⟩
            norm_num [sixCentralContains,sixCentralIntervals]
            exact ⟨by linarith,h4⟩
          · refine ⟨5,?_⟩
            norm_num [sixCentralContains,sixCentralIntervals]
            exact ⟨by linarith,hh⟩

/-- Exactly the ten signed outer rectangles from original caps-50.json.
Integer a endpoints have units 1/(9*256), p endpoints 21/(250*256).
No sampling; the proof covers every real coordinate including boundaries. -/
def sixOuterRectangles : Array (ℤ×ℤ×ℤ×ℤ×ℤ):=
  #[(-1,0,128,-256,256),(-1,128,256,-256,256),
    (1,0,64,-256,0),(1,64,128,-256,0),(1,0,64,0,256),(1,64,128,0,256),
    (1,128,192,-256,0),(1,192,256,-256,0),(1,128,192,0,256),(1,192,256,0,256)]

def sixOuterContains (i:Fin 10) (sig:ℤ) (a p:ℝ):Prop:=
  let t:=sixOuterRectangles.getD i.val (0,0,0,0,0)
  sig=t.1 ∧ (t.2.1:ℝ)/(9*256)≤a ∧ a≤(t.2.2.1:ℝ)/(9*256) ∧
    (t.2.2.2.1:ℝ)*21/(250*256)≤p ∧ p≤(t.2.2.2.2:ℝ)*21/(250*256)

theorem sixOuterRectangles_cover (sig:ℤ) (a p:ℝ)
    (hs:sig= -1∨sig=1) (ha0:0≤a) (ha1:a≤1/9) (hp:|p|≤21/250):
    ∃ i:Fin 10,sixOuterContains i sig a p:=by
  obtain ⟨hpl,hpu⟩:=abs_le.mp hp
  rcases hs with rfl|rfl
  · by_cases ha:a≤1/18
    · refine ⟨0,?_⟩
      norm_num [sixOuterContains,sixOuterRectangles]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · refine ⟨1,?_⟩
      norm_num [sixOuterContains,sixOuterRectangles]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · by_cases h0:a≤1/36
    · by_cases hsign:p≤0
      · refine ⟨2,?_⟩
        norm_num [sixOuterContains,sixOuterRectangles]
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
      · refine ⟨4,?_⟩
        norm_num [sixOuterContains,sixOuterRectangles]
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · by_cases h1:a≤1/18
      · by_cases hsign:p≤0
        · refine ⟨3,?_⟩
          norm_num [sixOuterContains,sixOuterRectangles]
          exact ⟨by linarith,by linarith,by linarith,by linarith⟩
        · refine ⟨5,?_⟩
          norm_num [sixOuterContains,sixOuterRectangles]
          exact ⟨by linarith,by linarith,by linarith,by linarith⟩
      · by_cases h2:a≤1/12
        · by_cases hsign:p≤0
          · refine ⟨6,?_⟩
            norm_num [sixOuterContains,sixOuterRectangles]
            exact ⟨by linarith,by linarith,by linarith,by linarith⟩
          · refine ⟨8,?_⟩
            norm_num [sixOuterContains,sixOuterRectangles]
            exact ⟨by linarith,by linarith,by linarith,by linarith⟩
        · by_cases hsign:p≤0
          · refine ⟨7,?_⟩
            norm_num [sixOuterContains,sixOuterRectangles]
            exact ⟨by linarith,by linarith,by linarith,by linarith⟩
          · refine ⟨9,?_⟩
            norm_num [sixOuterContains,sixOuterRectangles]
            exact ⟨by linarith,by linarith,by linarith,by linarith⟩

#print axioms sixCentralIntervals_cover
#print axioms sixOuterRectangles_cover
end
end ChapterSixVolume
