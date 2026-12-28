module
public import Hist56.PhysicalRows

@[expose] public section

/-! Horizontal charts use the same finite register table as the tilted charts.
Each proof of a register records polynomial dependence and exact recovery
after restriction to, and expansion from, the finite table. -/
namespace Ch6Upper.Plane56.Horizontal
open Polynomial StructureCompetition.RealProjection StructureCompetition.IsolatedGaps
open MF25.ChapterSix.HistoryJets MF25.ChapterSix.HistoryJets.Oriented
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 19000

private theorem rf (p:Pol) : RecordedRows (fun _=>p) := ⟨Rows.fixed p,fun _=>rfl⟩
private theorem rc (g i d:ℕ) (hg:g<10) (hi:i<2) (hd:d<57) :
    RecordedRows (fun v=>C (v g i d)) := by
  constructor
  · apply Rows.scalar
    exact ((PMap.proj (Fin.ofNat 57 d)).comp ((PMap.proj (Fin.ofNat 2 i)).comp (PMap.proj (Fin.ofNat 10 g)))).scalar
  · intro v;change C (v (g%10) (i%2) (d%57))=_
    rw [Nat.mod_eq_of_lt hg,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hd]
private theorem plus {f g : Params→Pol} (hf:RecordedRows f) (hg:RecordedRows g) :
    RecordedRows (fun v=>f v + g v) :=
  ⟨hf.poly.add hg.poly,fun v=>congrArg₂ (·+·) (hf.restore v) (hg.restore v)⟩
private theorem minus {f g : Params→Pol} (hf:RecordedRows f) (hg:RecordedRows g) :
    RecordedRows (fun v=>f v - g v) :=
  ⟨hf.poly.sub hg.poly,fun v=>congrArg₂ (·-·) (hf.restore v) (hg.restore v)⟩
private theorem times {f g : Params→Pol} (hf:RecordedRows f) (hg:RecordedRows g) :
    RecordedRows (fun v=>f v * g v) :=
  ⟨hf.poly.mul hg.poly,fun v=>congrArg₂ (·*·) (hf.restore v) (hg.restore v)⟩
private theorem cplus {f g :Params→ℝ} (a:RecordedRows (fun v=>C (f v))) (b:RecordedRows (fun v=>C (g v))) :
    RecordedRows (fun v=>C (f v + g v)) := by simpa only [map_add] using plus a b
private theorem cminus {f g :Params→ℝ} (a:RecordedRows (fun v=>C (f v))) (b:RecordedRows (fun v=>C (g v))) :
    RecordedRows (fun v=>C (f v - g v)) := by simpa only [map_sub] using minus a b
private theorem ctimes {f g :Params→ℝ} (a:RecordedRows (fun v=>C (f v))) (b:RecordedRows (fun v=>C (g v))) :
    RecordedRows (fun v=>C (f v * g v)) := by simpa only [map_mul] using times a b
private theorem rrQuad : RecordedRows quad := times
  (plus (rf X) (rc 1 0 0 (by decide) (by decide) (by decide)))
  (plus (rf X) (rc 1 1 0 (by decide) (by decide) (by decide)))
private theorem record17_l3 : RecordedRows Path17.l3 :=
  (plus (plus (times (rc 3 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 3 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 3 0 2 (by decide) (by decide) (by decide)) rrQuad))
private theorem record17_r3 : RecordedRows Path17.r3 :=
  (plus (plus (times (rc 3 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 3 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 3 1 2 (by decide) (by decide) (by decide)) rrQuad))
private theorem record17_p8 : RecordedRows Path17.p8 :=
  (times (plus source_quartic_rows record17_l3) (plus source_quartic_rows record17_r3))
private theorem record17_l4 : RecordedRows Path17.l4 :=
  (plus (plus (plus (times (rc 4 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 4 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 4 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 4 0 4 (by decide) (by decide) (by decide)) source_quartic_rows))
private theorem record17_r4 : RecordedRows Path17.r4 :=
  (plus (plus (times (rc 4 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 4 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 4 1 2 (by decide) (by decide) (by decide)) rrQuad))
private theorem record17_p12 : RecordedRows Path17.p12 :=
  (times (plus record17_p8 record17_l4) (plus source_quartic_rows record17_r4))
private theorem record17_l5 : RecordedRows Path17.l5 :=
  (plus (plus (plus (plus (times (rc 5 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 5 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 5 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 5 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 5 0 8 (by decide) (by decide) (by decide)) record17_p8))
private theorem record17_r5 : RecordedRows Path17.r5 :=
  (plus (plus (plus (plus (times (rc 5 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 5 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 5 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 5 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 5 1 8 (by decide) (by decide) (by decide)) record17_p8))
private theorem record17_p24 : RecordedRows Path17.p24 :=
  (times (plus record17_p12 record17_l5) (plus record17_p12 record17_r5))
private theorem record17_l6 : RecordedRows Path17.l6 :=
  (plus (plus (plus (plus (times (rc 6 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 6 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 6 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 6 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 6 0 8 (by decide) (by decide) (by decide)) record17_p8))
private theorem record17_r6 : RecordedRows Path17.r6 :=
  (plus (plus (plus (plus (times (rc 6 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 6 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 6 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 6 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (cminus (cplus (rc 5 0 8 (by decide) (by decide) (by decide)) (rc 5 1 8 (by decide) (by decide) (by decide))) (rc 6 0 8 (by decide) (by decide) (by decide))) record17_p8))
private theorem record17_p16 : RecordedRows Path17.p16 :=
  (minus (times (plus record17_p12 record17_l6) (plus record17_p12 record17_r6)) record17_p24)
private theorem record17_l7 : RecordedRows Path17.l7 :=
  (plus (plus (plus (plus (plus (times (rc 7 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 7 0 12 (by decide) (by decide) (by decide)) record17_p12))
private theorem record17_r7 : RecordedRows Path17.r7 :=
  (plus (plus (plus (plus (plus (times (rc 7 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 7 1 12 (by decide) (by decide) (by decide)) record17_p12))
private theorem record17_p32 : RecordedRows Path17.p32 :=
  (times (plus record17_p16 record17_l7) (plus record17_p16 record17_r7))
private theorem record17_l8 : RecordedRows Path17.l8 :=
  (plus (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 0 16 (by decide) (by decide) (by decide)) record17_p16)) (times (rc 8 0 24 (by decide) (by decide) (by decide)) record17_p24))
private theorem record17_r8 : RecordedRows Path17.r8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 1 16 (by decide) (by decide) (by decide)) record17_p16))
private theorem record17_p56 : RecordedRows Path17.p56 :=
  (times (plus record17_p32 record17_l8) (plus record17_p24 record17_r8))
private theorem record17_output : RecordedRows Path17.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 16 (by decide) (by decide) (by decide)) record17_p16)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 32 (by decide) (by decide) (by decide)) record17_p32)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record17_p56))
private theorem record18_r5 : RecordedRows Path18.r5 :=
  (plus (plus (times (rc 5 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 5 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 5 1 2 (by decide) (by decide) (by decide)) rrQuad))
private theorem record18_p16 : RecordedRows Path18.p16 :=
  (times (plus record17_p12 record17_l5) (plus source_quartic_rows record18_r5))
private theorem record18_l6 : RecordedRows Path18.l6 :=
  (plus (plus (plus (plus (plus (times (rc 6 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 6 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 6 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 6 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 6 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 6 0 12 (by decide) (by decide) (by decide)) record17_p12))
private theorem record18_r6 : RecordedRows Path18.r6 :=
  (plus (plus (plus (plus (plus (times (rc 6 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 6 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 6 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 6 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 6 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 6 1 12 (by decide) (by decide) (by decide)) record17_p12))
private theorem record18_p32 : RecordedRows Path18.p32 :=
  (times (plus record18_p16 record18_l6) (plus record18_p16 record18_r6))
private theorem record18_r7 : RecordedRows Path18.r7 :=
  (plus (plus (plus (plus (plus (times (rc 7 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (cminus (cplus (rc 6 0 12 (by decide) (by decide) (by decide)) (rc 6 1 12 (by decide) (by decide) (by decide))) (rc 7 0 12 (by decide) (by decide) (by decide))) record17_p12))
private theorem record18_p24 : RecordedRows Path18.p24 :=
  (minus (times (plus record18_p16 record17_l7) (plus record18_p16 record18_r7)) record18_p32)
private theorem record18_l8 : RecordedRows Path18.l8 :=
  (plus (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 0 16 (by decide) (by decide) (by decide)) record18_p16)) (times (rc 8 0 24 (by decide) (by decide) (by decide)) record18_p24))
private theorem record18_r8 : RecordedRows Path18.r8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 1 16 (by decide) (by decide) (by decide)) record18_p16))
private theorem record18_p56 : RecordedRows Path18.p56 :=
  (times (plus record18_p32 record18_l8) (plus record18_p24 record18_r8))
private theorem record18_output : RecordedRows Path18.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 16 (by decide) (by decide) (by decide)) record18_p16)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record18_p24)) (times (rc 9 0 32 (by decide) (by decide) (by decide)) record18_p32)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record18_p56))
private theorem record22_r4 : RecordedRows Path22.r4 :=
  (plus (plus (plus (times (rc 4 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 4 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 4 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 4 1 4 (by decide) (by decide) (by decide)) source_quartic_rows))
private theorem record22_p16 : RecordedRows Path22.p16 :=
  (times (plus record17_p8 record17_l4) (plus record17_p8 record22_r4))
private theorem record22_r5 : RecordedRows Path22.r5 :=
  (plus (plus (plus (times (rc 5 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 5 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 5 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 5 1 4 (by decide) (by decide) (by decide)) source_quartic_rows))
private theorem record22_p24 : RecordedRows Path22.p24 :=
  (times (plus record22_p16 record17_l5) (plus record17_p8 record22_r5))
private theorem record22_l6 : RecordedRows Path22.l6 :=
  (plus (plus (plus (plus (plus (times (rc 6 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 6 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 6 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 6 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 6 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 6 0 16 (by decide) (by decide) (by decide)) record22_p16))
private theorem record22_r6 : RecordedRows Path22.r6 :=
  (plus (plus (plus (plus (plus (times (rc 6 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 6 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 6 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 6 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 6 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 6 1 16 (by decide) (by decide) (by decide)) record22_p16))
private theorem record22_p48 : RecordedRows Path22.p48 :=
  (times (plus record22_p24 record22_l6) (plus record22_p24 record22_r6))
private theorem record22_l7 : RecordedRows Path22.l7 :=
  (plus (plus (plus (plus (plus (times (rc 7 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 7 0 16 (by decide) (by decide) (by decide)) record22_p16))
private theorem record22_r7 : RecordedRows Path22.r7 :=
  (plus (plus (plus (plus (plus (times (rc 7 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (cplus (cminus (cplus (rc 6 0 8 (by decide) (by decide) (by decide)) (rc 6 1 8 (by decide) (by decide) (by decide))) (rc 7 0 8 (by decide) (by decide) (by decide))) (cminus (ctimes (rc 6 0 16 (by decide) (by decide) (by decide)) (rc 6 1 16 (by decide) (by decide) (by decide))) (ctimes (rc 7 0 16 (by decide) (by decide) (by decide)) (cminus (cplus (rc 6 0 16 (by decide) (by decide) (by decide)) (rc 6 1 16 (by decide) (by decide) (by decide))) (rc 7 0 16 (by decide) (by decide) (by decide)))))) record17_p8)) (times (cminus (cplus (rc 6 0 16 (by decide) (by decide) (by decide)) (rc 6 1 16 (by decide) (by decide) (by decide))) (rc 7 0 16 (by decide) (by decide) (by decide))) record22_p16))
private theorem record22_p28 : RecordedRows Path22.p28 :=
  (minus (times (plus record22_p24 record22_l7) (plus record22_p24 record22_r7)) record22_p48)
private theorem record22_l8 : RecordedRows Path22.l8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 16 (by decide) (by decide) (by decide)) record22_p16)) (times (rc 8 0 24 (by decide) (by decide) (by decide)) record22_p24))
private theorem record22_r8 : RecordedRows Path22.r8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 16 (by decide) (by decide) (by decide)) record22_p16)) (times (rc 8 1 24 (by decide) (by decide) (by decide)) record22_p24))
private theorem record22_p56 : RecordedRows Path22.p56 :=
  (times (plus record22_p28 record22_l8) (plus record22_p28 record22_r8))
private theorem record22_output : RecordedRows Path22.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 16 (by decide) (by decide) (by decide)) record22_p16)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record22_p24)) (times (rc 9 0 28 (by decide) (by decide) (by decide)) record22_p28)) (times (rc 9 0 48 (by decide) (by decide) (by decide)) record22_p48)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record22_p56))
private theorem record23_l7 : RecordedRows Path23.l7 :=
  (plus (plus (plus (plus (plus (plus (times (rc 7 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 7 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 7 0 16 (by decide) (by decide) (by decide)) record17_p16))
private theorem record23_p40 : RecordedRows Path23.p40 :=
  (times (plus record17_p24 record23_l7) (plus record17_p16 record17_r7))
private theorem record23_r8 : RecordedRows Path23.r8 :=
  (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 12 (by decide) (by decide) (by decide)) record17_p12))
private theorem record23_p56 : RecordedRows Path23.p56 :=
  (times (plus record23_p40 record17_l8) (plus record17_p16 record23_r8))
private theorem record23_output : RecordedRows Path23.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 16 (by decide) (by decide) (by decide)) record17_p16)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 40 (by decide) (by decide) (by decide)) record23_p40)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record23_p56))
private theorem record24_r7 : RecordedRows Path24.r7 :=
  (plus (plus (plus (plus (times (rc 7 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 1 8 (by decide) (by decide) (by decide)) record17_p8))
private theorem record24_p28 : RecordedRows Path24.p28 :=
  (times (plus record17_p16 record17_l7) (plus record17_p12 record24_r7))
private theorem record24_r8 : RecordedRows Path24.r8 :=
  (plus (plus (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 1 16 (by decide) (by decide) (by decide)) record17_p16)) (times (rc 8 1 24 (by decide) (by decide) (by decide)) record17_p24))
private theorem record24_p56 : RecordedRows Path24.p56 :=
  (times (plus record24_p28 record17_l8) (plus record24_p28 record24_r8))
private theorem record24_output : RecordedRows Path24.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 16 (by decide) (by decide) (by decide)) record17_p16)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 28 (by decide) (by decide) (by decide)) record24_p28)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record24_p56))
private theorem record25_r6 : RecordedRows Path25.r6 :=
  (plus (plus (plus (plus (times (rc 6 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 6 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 6 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 6 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 6 1 8 (by decide) (by decide) (by decide)) record17_p8))
private theorem record25_p28 : RecordedRows Path25.p28 :=
  (times (plus record18_p16 record18_l6) (plus record17_p12 record25_r6))
private theorem record25_p24 : RecordedRows Path25.p24 :=
  (minus (times (plus record18_p16 record17_l7) (plus record17_p12 record24_r7)) record25_p28)
private theorem record25_l8 : RecordedRows Path25.l8 :=
  (plus (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 0 16 (by decide) (by decide) (by decide)) record18_p16)) (times (rc 8 0 24 (by decide) (by decide) (by decide)) record25_p24))
private theorem record25_r8 : RecordedRows Path25.r8 :=
  (plus (plus (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 1 16 (by decide) (by decide) (by decide)) record18_p16)) (times (rc 8 1 24 (by decide) (by decide) (by decide)) record25_p24))
private theorem record25_p56 : RecordedRows Path25.p56 :=
  (times (plus record25_p28 record25_l8) (plus record25_p28 record25_r8))
private theorem record25_output : RecordedRows Path25.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 16 (by decide) (by decide) (by decide)) record18_p16)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record25_p24)) (times (rc 9 0 28 (by decide) (by decide) (by decide)) record25_p28)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record25_p56))
private theorem record28_p20 : RecordedRows Path28.p20 :=
  (times (plus record22_p16 record17_l5) (plus source_quartic_rows record18_r5))
private theorem record28_p40 : RecordedRows Path28.p40 :=
  (times (plus record28_p20 record22_l6) (plus record28_p20 record22_r6))
private theorem record28_r7 : RecordedRows Path28.r7 :=
  (plus (plus (plus (plus (plus (times (rc 7 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 7 1 16 (by decide) (by decide) (by decide)) record22_p16))
private theorem record28_p36 : RecordedRows Path28.p36 :=
  (minus (times (plus record28_p20 record22_l7) (plus record28_p20 record28_r7)) record28_p40)
private theorem record28_l8 : RecordedRows Path28.l8 :=
  (plus (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 16 (by decide) (by decide) (by decide)) record22_p16)) (times (rc 8 0 20 (by decide) (by decide) (by decide)) record28_p20)) (times (rc 8 0 36 (by decide) (by decide) (by decide)) record28_p36))
private theorem record28_r8 : RecordedRows Path28.r8 :=
  (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8))
private theorem record28_p56 : RecordedRows Path28.p56 :=
  (times (plus record28_p40 record28_l8) (plus record22_p16 record28_r8))
private theorem record28_output : RecordedRows Path28.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 16 (by decide) (by decide) (by decide)) record22_p16)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record28_p20)) (times (rc 9 0 36 (by decide) (by decide) (by decide)) record28_p36)) (times (rc 9 0 40 (by decide) (by decide) (by decide)) record28_p40)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record28_p56))
private theorem record29_l8 : RecordedRows Path29.l8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 16 (by decide) (by decide) (by decide)) record22_p16)) (times (rc 8 0 20 (by decide) (by decide) (by decide)) record28_p20))
private theorem record29_r8 : RecordedRows Path29.r8 :=
  (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 16 (by decide) (by decide) (by decide)) record22_p16))
private theorem record29_p56 : RecordedRows Path29.p56 :=
  (times (plus record28_p36 record29_l8) (plus record28_p20 record29_r8))
private theorem record29_output : RecordedRows Path29.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 16 (by decide) (by decide) (by decide)) record22_p16)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record28_p20)) (times (rc 9 0 36 (by decide) (by decide) (by decide)) record28_p36)) (times (rc 9 0 40 (by decide) (by decide) (by decide)) record28_p40)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record29_p56))
private theorem record30_p20 : RecordedRows Path30.p20 :=
  (times (plus record17_p12 record17_l5) (plus record17_p8 record22_r5))
private theorem record30_r6 : RecordedRows Path30.r6 :=
  (plus (plus (plus (times (rc 6 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 6 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 6 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 6 1 4 (by decide) (by decide) (by decide)) source_quartic_rows))
private theorem record30_p16 : RecordedRows Path30.p16 :=
  (minus (times (plus record17_p12 record17_l6) (plus record17_p8 record30_r6)) record30_p20)
private theorem record30_l7 : RecordedRows Path30.l7 :=
  (plus (plus (plus (plus (plus (plus (times (rc 7 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 7 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 7 0 16 (by decide) (by decide) (by decide)) record30_p16))
private theorem record30_r7 : RecordedRows Path30.r7 :=
  (plus (plus (plus (plus (plus (plus (times (rc 7 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 7 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 7 1 16 (by decide) (by decide) (by decide)) record30_p16))
private theorem record30_p40 : RecordedRows Path30.p40 :=
  (times (plus record30_p20 record30_l7) (plus record30_p20 record30_r7))
private theorem record30_l8 : RecordedRows Path30.l8 :=
  (plus (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 0 16 (by decide) (by decide) (by decide)) record30_p16)) (times (rc 8 0 20 (by decide) (by decide) (by decide)) record30_p20))
private theorem record30_p56 : RecordedRows Path30.p56 :=
  (times (plus record30_p40 record30_l8) (plus record30_p16 record23_r8))
private theorem record30_output : RecordedRows Path30.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 16 (by decide) (by decide) (by decide)) record30_p16)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record30_p20)) (times (rc 9 0 40 (by decide) (by decide) (by decide)) record30_p40)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record30_p56))
private theorem record31_p36 : RecordedRows Path31.p36 :=
  (times (plus record30_p20 record30_l7) (plus record30_p16 record17_r7))
private theorem record31_r8 : RecordedRows Path31.r8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 1 16 (by decide) (by decide) (by decide)) record30_p16))
private theorem record31_p56 : RecordedRows Path31.p56 :=
  (times (plus record31_p36 record30_l8) (plus record30_p20 record31_r8))
private theorem record31_output : RecordedRows Path31.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 16 (by decide) (by decide) (by decide)) record30_p16)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record30_p20)) (times (rc 9 0 36 (by decide) (by decide) (by decide)) record31_p36)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record31_p56))
private theorem record35_p48 : RecordedRows Path35.p48 :=
  (times (plus record17_p24 record18_l6) (plus record17_p24 record18_r6))
private theorem record35_p36 : RecordedRows Path35.p36 :=
  (minus (times (plus record17_p24 record17_l7) (plus record17_p24 record17_r7)) record35_p48)
private theorem record35_l8 : RecordedRows Path35.l8 :=
  (plus (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 8 0 36 (by decide) (by decide) (by decide)) record35_p36))
private theorem record35_r8 : RecordedRows Path35.r8 :=
  (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows))
private theorem record35_p56 : RecordedRows Path35.p56 :=
  (times (plus record35_p48 record35_l8) (plus record17_p8 record35_r8))
private theorem record35_output : RecordedRows Path35.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 36 (by decide) (by decide) (by decide)) record35_p36)) (times (rc 9 0 48 (by decide) (by decide) (by decide)) record35_p48)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record35_p56))
private theorem record36_p32 : RecordedRows Path36.p32 :=
  (minus (times (plus record17_p24 record17_l7) (plus record17_p24 record18_r7)) record35_p48)
private theorem record36_l8 : RecordedRows Path36.l8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 0 24 (by decide) (by decide) (by decide)) record17_p24))
private theorem record36_p56 : RecordedRows Path36.p56 :=
  (times (plus record36_p32 record36_l8) (plus record17_p24 record23_r8))
private theorem record36_output : RecordedRows Path36.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 32 (by decide) (by decide) (by decide)) record36_p32)) (times (rc 9 0 48 (by decide) (by decide) (by decide)) record35_p48)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record36_p56))
private theorem record37_r7 : RecordedRows Path37.r7 :=
  (plus (plus (plus (plus (plus (times (rc 7 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (cminus (cplus (rc 6 0 8 (by decide) (by decide) (by decide)) (rc 6 1 8 (by decide) (by decide) (by decide))) (rc 7 0 8 (by decide) (by decide) (by decide))) record17_p8)) (times (cminus (cplus (rc 6 0 12 (by decide) (by decide) (by decide)) (rc 6 1 12 (by decide) (by decide) (by decide))) (rc 7 0 12 (by decide) (by decide) (by decide))) record17_p12))
private theorem record37_p28 : RecordedRows Path37.p28 :=
  (minus (times (plus record17_p24 record17_l7) (plus record17_p24 record37_r7)) record35_p48)
private theorem record37_r8 : RecordedRows Path37.r8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 1 24 (by decide) (by decide) (by decide)) record17_p24))
private theorem record37_p56 : RecordedRows Path37.p56 :=
  (times (plus record37_p28 record36_l8) (plus record37_p28 record37_r8))
private theorem record37_output : RecordedRows Path37.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 28 (by decide) (by decide) (by decide)) record37_p28)) (times (rc 9 0 48 (by decide) (by decide) (by decide)) record35_p48)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record37_p56))
private theorem record38_p20 : RecordedRows Path38.p20 :=
  (minus (times (plus record17_p12 record17_l6) (plus record17_p12 record25_r6)) record17_p24)
private theorem record38_l7 : RecordedRows Path38.l7 :=
  (plus (plus (plus (plus (plus (plus (times (rc 7 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 7 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 7 0 20 (by decide) (by decide) (by decide)) record38_p20))
private theorem record38_r7 : RecordedRows Path38.r7 :=
  (plus (plus (plus (plus (plus (plus (times (rc 7 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 7 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 7 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 7 1 20 (by decide) (by decide) (by decide)) record38_p20))
private theorem record38_p48 : RecordedRows Path38.p48 :=
  (times (plus record17_p24 record38_l7) (plus record17_p24 record38_r7))
private theorem record38_l8 : RecordedRows Path38.l8 :=
  (plus (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 0 20 (by decide) (by decide) (by decide)) record38_p20)) (times (rc 8 0 24 (by decide) (by decide) (by decide)) record17_p24))
private theorem record38_p56 : RecordedRows Path38.p56 :=
  (times (plus record38_p48 record38_l8) (plus record17_p8 record35_r8))
private theorem record38_output : RecordedRows Path38.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record38_p20)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 48 (by decide) (by decide) (by decide)) record38_p48)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record38_p56))
private theorem record39_p44 : RecordedRows Path39.p44 :=
  (times (plus record17_p24 record38_l7) (plus record38_p20 record17_r7))
private theorem record39_p56 : RecordedRows Path39.p56 :=
  (times (plus record39_p44 record38_l8) (plus record17_p12 record28_r8))
private theorem record39_output : RecordedRows Path39.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record38_p20)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 44 (by decide) (by decide) (by decide)) record39_p44)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record39_p56))
private theorem record40_p36 : RecordedRows Path40.p36 :=
  (times (plus record17_p24 record38_l7) (plus record17_p12 record24_r7))
private theorem record40_p56 : RecordedRows Path40.p56 :=
  (times (plus record40_p36 record38_l8) (plus record38_p20 record23_r8))
private theorem record40_output : RecordedRows Path40.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record38_p20)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 36 (by decide) (by decide) (by decide)) record40_p36)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record40_p56))
private theorem record41_r7 : RecordedRows Path41.r7 :=
  (plus (plus (plus (times (rc 7 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 7 1 4 (by decide) (by decide) (by decide)) source_quartic_rows))
private theorem record41_p32 : RecordedRows Path41.p32 :=
  (times (plus record17_p24 record38_l7) (plus record17_p8 record41_r7))
private theorem record41_r8 : RecordedRows Path41.r8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 1 20 (by decide) (by decide) (by decide)) record38_p20))
private theorem record41_p56 : RecordedRows Path41.p56 :=
  (times (plus record41_p32 record38_l8) (plus record17_p24 record41_r8))
private theorem record41_output : RecordedRows Path41.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record38_p20)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 32 (by decide) (by decide) (by decide)) record41_p32)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record41_p56))
private theorem record42_p32 : RecordedRows Path42.p32 :=
  (times (plus record38_p20 record17_l7) (plus record17_p12 record24_r7))
private theorem record42_p56 : RecordedRows Path42.p56 :=
  (times (plus record42_p32 record38_l8) (plus record17_p24 record41_r8))
private theorem record42_output : RecordedRows Path42.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record38_p20)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 32 (by decide) (by decide) (by decide)) record42_p32)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record42_p56))
private theorem record43_r7 : RecordedRows Path43.r7 :=
  (plus (plus (times (rc 7 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 7 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 7 1 2 (by decide) (by decide) (by decide)) rrQuad))
private theorem record43_p28 : RecordedRows Path43.p28 :=
  (times (plus record17_p24 record38_l7) (plus source_quartic_rows record43_r7))
private theorem record43_r8 : RecordedRows Path43.r8 :=
  (plus (plus (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 1 20 (by decide) (by decide) (by decide)) record38_p20)) (times (rc 8 1 24 (by decide) (by decide) (by decide)) record17_p24))
private theorem record43_p56 : RecordedRows Path43.p56 :=
  (times (plus record43_p28 record38_l8) (plus record43_p28 record43_r8))
private theorem record43_output : RecordedRows Path43.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record38_p20)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 28 (by decide) (by decide) (by decide)) record43_p28)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record43_p56))
private theorem record44_p28 : RecordedRows Path44.p28 :=
  (times (plus record38_p20 record17_l7) (plus record17_p8 record41_r7))
private theorem record44_p56 : RecordedRows Path44.p56 :=
  (times (plus record44_p28 record38_l8) (plus record44_p28 record43_r8))
private theorem record44_output : RecordedRows Path44.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record38_p20)) (times (rc 9 0 24 (by decide) (by decide) (by decide)) record17_p24)) (times (rc 9 0 28 (by decide) (by decide) (by decide)) record44_p28)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record44_p56))
private theorem record46_p40 : RecordedRows Path46.p40 :=
  (times (plus record30_p20 record18_l6) (plus record30_p20 record18_r6))
private theorem record46_p28 : RecordedRows Path46.p28 :=
  (minus (times (plus record30_p20 record17_l7) (plus record30_p20 record18_r7)) record46_p40)
private theorem record46_l8 : RecordedRows Path46.l8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 0 20 (by decide) (by decide) (by decide)) record30_p20))
private theorem record46_r8 : RecordedRows Path46.r8 :=
  (plus (plus (plus (plus (plus (plus (times (rc 8 1 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 8 1 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 8 1 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 8 1 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 8 1 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 8 1 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 8 1 20 (by decide) (by decide) (by decide)) record30_p20))
private theorem record46_p56 : RecordedRows Path46.p56 :=
  (times (plus record46_p28 record46_l8) (plus record46_p28 record46_r8))
private theorem record46_output : RecordedRows Path46.output :=
  (plus (plus (plus (plus (plus (plus (plus (plus (plus (times (rc 9 0 0 (by decide) (by decide) (by decide)) (rf 1)) (times (rc 9 0 1 (by decide) (by decide) (by decide)) (rf X))) (times (rc 9 0 2 (by decide) (by decide) (by decide)) rrQuad)) (times (rc 9 0 4 (by decide) (by decide) (by decide)) source_quartic_rows)) (times (rc 9 0 8 (by decide) (by decide) (by decide)) record17_p8)) (times (rc 9 0 12 (by decide) (by decide) (by decide)) record17_p12)) (times (rc 9 0 20 (by decide) (by decide) (by decide)) record30_p20)) (times (rc 9 0 28 (by decide) (by decide) (by decide)) record46_p28)) (times (rc 9 0 40 (by decide) (by decide) (by decide)) record46_p40)) (times (rc 9 0 56 (by decide) (by decide) (by decide)) record46_p56))
theorem all_rows (l : HLabel) : RecordedRows (horizontalOutput l) := by
  cases l with
  | h17 => exact record17_output
  | h18 => exact record18_output
  | h22 => exact record22_output
  | h23 => exact record23_output
  | h24 => exact record24_output
  | h25 => exact record25_output
  | h28 => exact record28_output
  | h29 => exact record29_output
  | h30 => exact record30_output
  | h31 => exact record31_output
  | h35 => exact record35_output
  | h36 => exact record36_output
  | h37 => exact record37_output
  | h38 => exact record38_output
  | h39 => exact record39_output
  | h40 => exact record40_output
  | h41 => exact record41_output
  | h42 => exact record42_output
  | h43 => exact record43_output
  | h44 => exact record44_output
  | h46 => exact record46_output

#print axioms all_rows
end
end Ch6Upper.Plane56.Horizontal
