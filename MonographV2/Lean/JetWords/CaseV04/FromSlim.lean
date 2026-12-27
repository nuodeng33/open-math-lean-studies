import JetWords.Slim.Passage
import JetWords.Slim.V04.Data

namespace JetWords.CaseV04
def m : Layout := Slim.V04.m
def d : Test := Slim.V04.d.lift
def xs : Array Input := Slim.V04.xs.map Slim.Input.lift

theorem from_checked
    (ok : Slim.accepts Slim.V04.m Slim.V04.xs Slim.sevenCubeOps Slim.sevenCubeEnds Slim.V04.d = true) :
    accepts m xs ChapterSixVolume.sevenCubeOps ChapterSixVolume.sevenCubeEnds d = true :=
  Slim.cube_transfer ok

#print axioms from_checked
end JetWords.CaseV04
