import JetWords.Slim.Passage
import JetWords.Slim.V05.Data

namespace JetWords.CaseV05
def m : Layout := Slim.V05.m
def d : Test := Slim.V05.d.lift
def xs : Array Input := Slim.V05.xs.map Slim.Input.lift

theorem from_checked
    (ok : Slim.accepts Slim.V05.m Slim.V05.xs Slim.sevenCubeOps Slim.sevenCubeEnds Slim.V05.d = true) :
    accepts m xs ChapterSixVolume.sevenCubeOps ChapterSixVolume.sevenCubeEnds d = true :=
  Slim.cube_transfer ok

#print axioms from_checked
end JetWords.CaseV05
