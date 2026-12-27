"""Validate the recorded Chapter 3 graph and optionally rebuild the entire closure."""
from __future__ import annotations

import argparse
from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LOCK = Path("StructureCompetition/Lean")
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
FLAGS = ["-j1", "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-R", "."]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = {"Lean", "Init", "Mathlib", "Std", "Batteries", "Qq", "Aesop"}
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return sha256(data).hexdigest()


def normalized(f):
    return f.read_bytes().replace(b"\r\n", b"\n")


def loads(file):
    return json.loads(file.read_bytes())


def file_for(module):
    require(all(s.isidentifier() for s in module.split(".")), module)
    return Path(*module.split(".")).with_suffix(".lean")


def source(repo, name, info):
    roots = {"here": HERE / "Lean", "legacy": repo / "Monograph/Legacy4371",
             "shift": repo / "MonographV2/Shift/Lean",
             "finite": repo / "MonographV2/Finite/Lean", "core": repo / LOCK}
    key = info["root"]
    require(key in roots, key)
    data = normalized(roots[key] / file_for(name))
    require(digest(data) == info["source"], name + " source")
    if info.get("all_crlf"):
        require(info.get("final_crlf") and data.endswith(b"\n"), name + " line endings")
        data = data.replace(b"\n", b"\r\n")
    elif info.get("final_crlf"):
        data = data[:-1]+b"\r\n"
    require(digest(data) == info["compiled_source"], name + " compiled source")
    return data


def clean(text, name):
    require(not re.search(r"(?im)(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx)\b",
                          text), name)


# Both row files unfold the same definition in QuarterRankModel. The shared
# client QuarterRankHead imports both. Keep both generated equation records.
# Both shape proofs use the same Laurent coefficient function.
ACTUAL = "MF25.ReflectionSixthPacket.Source.Calc.actual.eq_1"
ACTUAL_DIGEST = "f1caec63586740d162903b967d38e8cbc132b880d2e40d90112f55b906179bfa"
ELL = "MF25.ReflectionSixthPacket.RatJet.Sixth.ell.eq_1"
ELL_DIGEST = "bbf33471c92568114081453cf467e324094468bf3ab94d06eee28b1e017ec39a"
DIVISION_FIELDS = ({"MF25.ReflectionSixthPacket.Source.Division." + field + ".eq_1"
                    for field in ("k", "N", "projected", "l", "J", "Q", "D", "Remainder")} |
                   {"MultiplicationBudget.BRowBridge.shiftR" + str(i) + ".eq_1" for i in (1, 2, 3)})
DIVISION_DIGEST = "4fbccacca4d73f480d53c3f5e3a50bbe60152ffb2bd9e3ad4d2be3d7445fdc8f"
SEVENTH = "MultiplicationBudget.BReflection.QuarterRank.seventh.eq_1"
SEVENTH_DIGEST = "81e760207d13092a8bd7b229750545f617e85ce127e813abaf3d0711a5b1e923"


# Distinct imports can generate equations for the same definition. These
# complete audit digests pin the module, exact equation set and axiom list.
RANK_LABEL = "MultiplicationBudget.BReflection.QuarterRank.rankB."
RANK_EQUATIONS = {RANK_LABEL + "eq_" + str(i) for i in range(1, 16)}
RANK_MATCH = {RANK_LABEL + "match_1.congr_eq_" + str(i) for i in range(1, 16)}
POLE_REPORTS = {
    "PoleDegreeAudita260587468c2": (
        "97e85787703b901870d1f627b0508ac5aa1d5ce1e0bea5a84c1cf6f3ebc3c68e", {
            "QuarterRankMatrixMap": {
                **{name: 3 for name in RANK_EQUATIONS},
                **{name: 1 for name in RANK_MATCH},
            },
            "QuarterRankMatrixLinear": {
                **{name: 3 for name in RANK_EQUATIONS},
                **{name: 1 for name in RANK_MATCH},
            },
            "QuarterRankMatrixStructure": {
                **{name: 3 for name in RANK_EQUATIONS},
                **{name: 1 for name in RANK_MATCH},
            },
        }),
    "PoleEscapeAudit83c82252c970": (
        "1f700a768000207c225701e0465fbb58759ee4704cca8283429e638c5240c736", {
            "FirstPoleEscape": {
                "MultiplicationBudget.BReflection.Semilinear.fixedResidueAuto.congr_simp": 3,
                "MultiplicationBudget.BReflection.Semilinear.restrictInvolution.congr_simp": 3,
            },
        }),
    "PoleDegreeAudit0abe4dd803d9": (
        "e5ec8abdeeda8e03792d1b79e8f0ac85b28843052236a41280255f65a07da46b", {
            "ActualPencilMassSplit": {
                "MultiplicationBudget.BReflection.Semilinear.fixedResidueAuto.congr_simp": 3,
                "MultiplicationBudget.BReflection.Semilinear.fractionSign.congr_simp": 3,
                "MultiplicationBudget.BReflection.Semilinear.restrictInvolution.congr_simp": 3,
            },
        }),
    "PoleDegreeAuditdbaee52e934f": (
        "719fe8b4e2d6a758f86206ceb77d94b3aba7e63fbdf3792911554f1fbe198d20", {
            "FirstPoleCoordinates": {
                "MultiplicationBudget.BReflection.Semilinear.fractionSign.congr_simp": 3,
            },
        }),
    "PoleDegreeAudit026b3d30421a": (
        "0ad1d8514d5c01b86f4c25132dffb66a5635fe8a9e0c2098840670cc7a0699a3", {
            "FirstRank.Transport": {
                "MultiplicationBudget.BReflection.Semilinear.fractionSign.congr_simp": 3,
            },
        }),
    "PoleDegreeAudit95e971eb046a": (
        "5909983be58fc0cd5046a4d0e93f62935fcee3ded89f6ca630498fdb7764b162", {
            "SecondRankPhysical": {
                "MultiplicationBudget.BReflection.Semilinear.fractionSign.congr_simp": 3,
            },
            "QuarterRankDVR": {
                "MultiplicationBudget.StagesB.color.eq_1": 0,
                "MultiplicationBudget.StagesB.src₂.eq_1": 0,
            },
        }),
    "PlaceBothba08005580913": (
        "25336de7434a9c5bdb00823c9d3e414c7424beca5795a203dd3dbb53acb5549d", {
            "SecondActualDualGrade": {
                "MultiplicationBudget.BReflection.Semilinear.fractionSign.congr_simp": 3,
            },
            "SecondFiniteActualConstantScalar": {
                "MultiplicationBudget.BReflection.Semilinear.secondOriginalDualTarget.eq_1": 3,
            },
            "SecondOriginalHighQuadratic": {
                "MultiplicationBudget.BRowBridge.secV.eq_1": 3,
            },
        }),
    "SplitNumeratorBounds": (
        "596aa06d098d282ea62717765bb5686d9cb6547a4b01bf46b1a205f1de375876", {
            "SecondFiniteActualHighBounds": {
                "MultiplicationBudget.BReflection.Semilinear.secondOriginalDualTarget.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.secondDualTargetLabels.eq_1": 0,
            },
        }),
    "SixthCellsAudit91f51a04b73b": (
        "8574af4f0fc34b36cc14ea4ae5b5bf5474349763e8184510339be02720488dd2", {
            "SixthBranchQuotients": {
                "MultiplicationBudget.BRowBridge.secS.eq_1": 3,
            },
        }),
    "PlacePivot42f18976eff3f": (
        "a6073cb8530990e46d7862e2698e70a229876224790bac9ce00112c74d6f9822", {
            "FirstPoleQTerms": {
                "MultiplicationBudget.BRowBridge.secS.eq_1": 3,
            },
        }),
    "FirstDVRPlain": (
        "980a1b933663830b84512c889e27dcc0333e3b4488af74303415d7ea0ac9b94f", {
            "FirstRank.Point": {
                "MultiplicationBudget.StagesB.color.eq_1": 0,
            },
        }),
    "SecondPoleAudit07efb395a4a325": (
        "7816b8af9a5aa185c18a5e2911264b930ec18d41c63afa1da8deb4cf57f93ba9", {
            "SecondPoleLinkOpenRows": {
                "MultiplicationBudget.StagesB.exchange.eq_1": 3,
                "MultiplicationBudget.StagesB.srcSwap.eq_1": 3,
            },
        }),
    "SecondPoleAuditfc4da6d879f39e": (
        "92f44f245c245ed35ecf0f361b192fdba13caf62307ec3096b17c5b8105a53d5", {
            "SecondPoleLinkHead": {
                "MultiplicationBudget.StagesB.exchange.eq_1": 3,
            },
        }),
    "SecondPoleAudit34e8a3537b52b3": (
        "767c5e492d9dd9bd74fb5cdf80e3c8e3cc4d130d478f8e231843693bb9b730b2", {
            "SecondPoleLinkBase": {
                "MultiplicationBudget.StagesB.src₂.eq_1": 0,
            },
        }),
    "SecondPoleAudit8f2572469a32fa": (
        "8b9e1a03ca05f8f28e6b44b96a53a7a6308dcd628d703756fe5604d7a8d1bc57", {
            "SecondPoleLinkTenQuadratic": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.shiftPair.eq_1": 3,
            },
            "SecondPoleLinkPairInputs": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.shiftPair.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.actualSecondShiftedA.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.secondFiniteShiftedB.eq_1": 3,
            },
            "SecondPoleLinkSevenInputs": {
                "MultiplicationBudget.BReflection.Semilinear.actualSecondShiftedA.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.secondFiniteShiftedB.eq_1": 3,
            },
            "SecondPoleLinkCubicOriginal": {
                "MultiplicationBudget.BRowBridge.secS.eq_1": 3,
            },
        }),
    "SecondPoleAudit7cc28e4ca0686c": (
        "5a03cb50193ec8368a78acb871645e5ca786d711554b400fe3411b4f27cc0656", {
            "SecondPoleLinkLostTop": {
                "MultiplicationBudget.BReflection.Semilinear.actualSecondShiftedA.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.secondFiniteShiftedB.eq_1": 3,
            },
        }),
    "SixthBridgeAuditdb25de486bbc": (
        "a93c94545c1696019e9498218dd18d9cd6884d79a44532a7aaa8813f38fc666b", {
            "SixthBranchWeighted": {
                "MultiplicationBudget.BRowBridge.lOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.pOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.vOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.wOf.eq_1": 3,
            },
        }),
    "PeakFifthAuditb2c89944c5de": (
        "ca7979c351333907e61c54e620dda66896b2b4945081d147ccc26b21dda3c3ab", {
            "FirstPeakSmall": {
                "MultiplicationBudget.BRowBridge.lOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.pOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.vOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.wOf.eq_1": 3,
            },
            "FirstPeakSeven": {
                "MultiplicationBudget.BRowBridge.secD.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secR.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secV.eq_1": 3,
            },
            "FirstPeakDilate": {
                "MultiplicationBudget.BRowBridge.secD.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secQuot.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secR.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secV.eq_1": 3,
            },
        }),
    "PlacePivotd0b85919f2e87": (
        "afa6b140d602cf3c029248c7c87ad29d77ed87ef93e07a6e49fcd8c33858970e", {
            "SecondOriginalShiftRows": {
                "MultiplicationBudget.BRowBridge.secQuot.eq_1": 3,
            },
        }),
    "SecondPoleRowsAuditcff348d77494": (
        "cb60734b3d175d3b626c8978583fc6970df28497501ff65c432fd6e0941af1e5", {
            "SecondOriginalConstantShift": {
                "MultiplicationBudget.BRowBridge.secR.eq_1": 3,
            },
        }),
    "PoleRatioParts3ada5b5d0884": (
        "74f7ff03d6beb1ffbeda2a15bc74aa0e583022ea102cfa563153a4ba6bb58b1c", {
            "FirstPoleRatioUpper": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.beta.congr_simp": 3,
            },
        }),
    "PoleFiniteHighParts5a1eb8eb3681": (
        "90abb327852d4d6628ffe6316a7a5b15ca36e880d23e598733c9da62760481d0", {
            "FirstPoleAxisSweep": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.beta.congr_simp": 3,
            },
            "FirstPoleAxisSwitch": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.freeFactor.congr_simp": 3,
            },
            "FirstPoleAxisOrdinary": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.freeFactor.congr_simp": 3,
            },
            "FirstPoleAxisConstraints": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.freeFactor.congr_simp": 3,
            },
        }),
    "Tenth151Audit57b510505a14": (
        "8ed696d7c3f2f5d0a31b1642432adba174c239c133d01f117aa82b6dbe371eba", {
            "BReflection.NinthTermsEval": {
                "MultiplicationBudget.BReflection.Ninth.nrow0.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow1.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow10.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow2.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow3.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow4.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow5.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow6.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow7.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow8.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow9.eq_1": 3,
            },
            "BReflection.TenthGTermsData": {
                "MultiplicationBudget.BReflection.TenthG.nrow0.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow1.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow2.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow3.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow4.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow5.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow6.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow7.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow8.eq_1": 3,
            },
            "BReflection.TenthGArchiveMap01": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
        }),
    "NinthActualParts6f113066a2ec": (
        "6728dfd47cd76790c3dac7313ad9cfd3fbce554495a6f18dcc400f902b2f3f1a", {
            "BReflection.NinthRowsCoefficients": {
                "MultiplicationBudget.BReflection.Ninth.nrow0.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow1.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow10.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow2.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow3.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow4.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow5.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow6.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow7.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow8.eq_1": 3,
                "MultiplicationBudget.BReflection.Ninth.nrow9.eq_1": 3,
            },
        }),
    "TenthActualParts45b5ad681a83": (
        "f44edee9c68a8483daff142b98281f07900f07c601a4d25eb04f9d900b6dd1b8", {
            "BReflection.TenthGRowsCoefficients": {
                "MultiplicationBudget.BReflection.TenthG.nrow0.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow1.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow2.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow3.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow4.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow5.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow6.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow7.eq_1": 3,
                "MultiplicationBudget.BReflection.TenthG.nrow8.eq_1": 3,
            },
        }),
    "TenthActualPartsa4a6e18e9516": (
        "23f10884d8ecf31076a54f5233ec8718bd8c739aaa899e89607894d98ddd33da", {
            "BReflection.TenthGArchiveMap02": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
        }),
    "NinthActualPartsaac739ff7be5": (
        "0ed752da028512747be4c952501e15c7dbade78941c1d0b1322822c9d133d085", {
            "BReflection.NinthArchiveMap04": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
            "BReflection.NinthArchiveMap03": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
            "BReflection.NinthArchiveMap05": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
        }),
    "ActualShiftPlain": (
        "390a4f62dd1cbf75d49762ab92c9584974500369191de4418e979d1ab114cf9d", {
            "SecondActualShiftNormalized": {
                "MultiplicationBudget.BReflection.Semilinear.secondFiniteShiftedB.eq_1": 3,
            },
            "SecondActualCorrectedShift": {
                "MultiplicationBudget.BReflection.Semilinear.secondOriginalDualTarget.eq_1": 3,
            },
            "SecondFiniteActualLeading": {
                "MultiplicationBudget.BReflection.Semilinear.secondOriginalDualTarget.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.secondOriginalOddRow.eq_1": 3,
            },
            "SecondFiniteActualCubicRows": {
                "MultiplicationBudget.BReflection.Semilinear.secondOriginalOddRow.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.secondOriginalEvenRow.eq_1": 3,
            },
            "SecondFiniteLowProgram": {
                "MultiplicationBudget.BRowBridge.secV.eq_1": 3,
            },
        }),
    "PeakFiniteExitsAudit8f38f886172a": (
        "9ed86d4621f8f193aa99e203189b824ffcb3a03db348b14652b0c9c1f0857ed2", {
            "FirstPeakPoleTen": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Head.formula_p3.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Head.formula_p5.eq_1": 3,
            },
            "FirstPeakNinthLow": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Head.formula_p3.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Head.formula_p5.eq_1": 3,
            },
            "FirstPeakFiniteExits": {
                "MF25.ReflectionSixthPacket.Constant.J.eq_1": 3,
            },
        }),
    "TenModule": (
        "d309618fb709e816c969e760e758e38c4687c58d2706000bce964df8ee16f1d5", {
            "BBoxes.Box0": {
                "MultiplicationBudget.Cubic32.chart.eq_1": 2,
            },
            "BBoxes.Box1": {
                "MultiplicationBudget.Cubic32.chart.eq_1": 2,
            },
            "BBoxes.Box3": {
                "MultiplicationBudget.Cubic32.chart.eq_1": 2,
            },
            "BBoxes.Box5": {
                "MultiplicationBudget.Cubic32.chart.eq_1": 2,
            },
            "BBoxes.Box7": {
                "MultiplicationBudget.Cubic32.chart.eq_1": 2,
            },
        }),
    "SixthCompleteExact": (
        "59d42c772b74c5b9b6fb29150916c7849adc928e025499222a8d6f85802cd3c6", {
            "SixthBranchReciprocal": {
                "MF25.ReflectionSixthPacket.Source.Division.rev.eq_1": 3,
            },
        }),
    "PeakOcticRankAuditf45f9dc69d81": (
        "d34ec87e32b0de16251533502b686ca9a970d7ff430e780e76bf47b8aae80fbe", {
            "FirstPeakSixReciprocal": {
                "MF25.ReflectionSixthPacket.Source.Division.rev.eq_1": 3,
            },
        }),
    "SecondPoleAuditd1850dc9f55d08": (
        "5b8bfb1888a6744e197cbdd9956a595d891f203e3780590561f5f73a3d3d4171", {
            "SecondPoleLinkPeakExtraAlphaValuesBQ": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha.word.eq_1": 3,
            },
            "SecondPoleLinkPeakExtraAlphaCertQOne": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha.word.eq_1": 3,
            },
            "SecondPoleLinkPeakExtraAlphaValuesP": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha.word.eq_1": 3,
            },
        }),
    "SecondPoleAudit80083f91e3303b": (
        "3f1f5af9aa9cc0a356525e67c94d9a02b659e2df1ec9fc1a28cb499cf55ebbcf", {
            "SecondPoleLinkShiftScales": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.ShiftForm.row.eq_1": 1,
            },
        }),
    "SecondPoleAuditf9e4334baf9811": (
        "68ba1a5e941ad873dd71be06115c9378d2674a29c1e79e07c74d679085d3c4b3", {
            "SecondPoleLinkShiftDifference": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.ShiftForm.row.eq_1": 1,
            },
            "SecondPoleLinkJetPairCore": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.modelLow.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.modelY.eq_1": 3,
                "MultiplicationBudget.BRowBridge.finiteHighTriple.eq_1": 3,
                "MultiplicationBudget.BRowBridge.finiteLowT.eq_1": 3,
            },
            "SecondPoleLinkShiftCuts": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.modelLow.eq_1": 3,
            },
            "SecondPoleLinkJetPair": {
                "MultiplicationBudget.BRowBridge.finiteConstantProgram.eq_1": 3,
            },
        }),
    "SecondPoleAudit0852700a2f9f73": (
        "b050bd09e3adf9f479bed275251de7dd8d943e87a804615d1e8438e16fb12792", {
            "SecondPoleLinkJetLayer": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.modelLow.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.modelY.eq_1": 3,
            },
        }),
    "SecondPoleAudit13dac01d1fb081": (
        "467bfe2b78c3ffc1566d6d86f1d1568f4ec75d53347e095fe025003d5780fa73", {
            "SecondPoleLinkSourceRank": {
                "MultiplicationBudget.BReflection.Semilinear.secondDualTargetLabels.eq_1": 0,
            },
            "SecondPoleLinkCubicInput": {
                "MultiplicationBudget.BReflection.Semilinear.secondOriginalEvenRow.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.secondOriginalOddRow.eq_1": 3,
            },
            "SecondPoleLinkVert": {
                "MultiplicationBudget.StagesB.srcSwap.eq_1": 3,
            },
        }),
    "SecondOrdinaryParts8584496baa21": (
        "985d2b3187637bebf24576601d6634cf146ecee02cea4d34c426070f7ad0b2b6", {
            "SecondFiniteActualMixedScalar": {
                "MultiplicationBudget.BReflection.Semilinear.secondOriginalDualTarget.eq_1": 3,
            },
        }),
    "SecondChartJoinPartsdac0e8acb69d": (
        "ab80479d165cf97858be48fcaa7159584ea950357fe35260a313ef995188f694", {
            "SecondFiniteConstantProjection": {
                "MultiplicationBudget.BRowBridge.finiteConstantProgram.eq_1": 3,
            },
        }),
    "RowSpecializationAuditadcf91777e7a": (
        "dd4ac580a1ca49d8f7d7147e0304ff16290d2c2cdd5bb9fe4020223953cefd0e", {
            "BRowNatural": {
                "MultiplicationBudget.BRowBridge.half.eq_1": 3,
                "MultiplicationBudget.BRowBridge.third.eq_1": 3,
            },
        }),
    "SecondOrdinaryParts3f9570863b0b": (
        "9ce6bc22fea5b5efcc383db79c15124de10525f7e179bb75927ab17718079217", {
            "SecondFiniteBiJetActualT4": {
                "MultiplicationBudget.BRowBridge.half.eq_1": 3,
            },
        }),
    "SecondOrdinaryPartsb07a8c1548af": (
        "ea14e46493d758235e7482ab801afd4fc2765bc6348da5b5eabc9da051da1343", {
            "SecondFiniteBiJetActualT1": {
                "MultiplicationBudget.BRowBridge.third.eq_1": 3,
            },
        }),
    "PoleTiedBaseParts7583c9550d94": (
        "6196437401d35f271e9aa2738d67230ce6ad623d7a86830be05ae5645d2735fc", {
            "FirstPoleTiedModel": {
                "MultiplicationBudget.BRowBridge.lOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.pOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secD.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secQuot.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secR.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secV.eq_1": 3,
                "MultiplicationBudget.BRowBridge.vOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.wOf.eq_1": 3,
            },
        }),
    "PoleUpperJoinedPartseb7739a9aceb": (
        "1e35fe2972dde2be2df0472698292bc61220797836b0137464295061c6454ba7", {
            "FirstPoleWideSystem": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.adjustedJ.eq_1": 3,
            },
        }),
    "PoleUpperSystemsParts3413af3b3d3d": (
        "bdfd0a15a0812eb06898b99a74f271e9306b31a58b2b08e974f529b9a50661d3", {
            "FirstPoleWideLocal": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.adjustedJ.eq_1": 3,
            },
        }),
    "PoleUpperJoinedParts5f35f5a05d08": (
        "95b28b3bfd2c580b35fb540f87a78743524099398f74c14f69371c48474f4064", {
            "FirstPoleWideRowUpper": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.directionN.eq_1": 3,
            },
            "FirstPoleWideSupport": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.directionN.eq_1": 3,
            },
            "FirstPoleWideData": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.e7.eq_1": 3,
            },
        }),
    "PoleUpperJoinedParts60adb7a4a415": (
        "c69d3dff4c8d2604e9c3cf6d72b4de43d682344084b92fbd03efe10ffea3a325", {
            "FirstPoleFreeSeven": {
                "MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.e7.eq_1": 3,
            },
        }),
    "PeakGrowthAudit4571d20a1139": (
        "0e144cf8f05778a223d1a03d4e9b0fd5bc22bcd6d27a355b99aa228a912eb651", {
            "FirstPeakTenthIntegral": {
                "MF25.ReflectionSixthPacket.Constant.J.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.entry.congr_simp": 3,
            },
            "FirstPeakTenthLift": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.family.eq_1": 3,
            },
            "FirstPeakOcticPairedIntegral": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h0.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h1.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h10.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h2.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h3.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h4.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h5.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h6.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h7.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h8.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h9.eq_1": 3,
            },
            "FirstPeakSixRead": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.entry.congr_simp": 3,
                "MultiplicationBudget.BReflection.GeometricMass.rat.eq_1": 3,
            },
            "FirstPeakConic": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.restrictResidue.congr_simp": 3,
            },
            "FirstPeakLayerInitial": {
                "MultiplicationBudget.BReflection.GeometricMass.rat.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.dilate.eq_1": 3,
            },
            "FirstPeakLayerFactors": {
                "MultiplicationBudget.BRowBridge.lOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.pOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secD.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secQuot.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secR.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secV.eq_1": 3,
                "MultiplicationBudget.BRowBridge.vOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.wOf.eq_1": 3,
            },
            "FirstPeakSixScale": {
                "MultiplicationBudget.StagesB.dst₁.eq_1": 0,
            },
        }),
    "PeakGrowthAuditdac78f3959ad": (
        "067bd2da3b7d4fd707571f0fca0d104e3efefdd88ece02aafe2e733a38820ed4", {
            "FirstPeakSixMixedLift": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.family.eq_1": 3,
            },
            "FirstPeakPoleLayerTable1": {
                "MF25.ReflectionSixthPacket.Source.Calc.check.eq_1": 3,
            },
        }),
    "PeakGrowthAuditbb2d6b501573": (
        "06234e20b3d637087f0fa076eb7607978f298d0da26956ff9829e4a678df6099", {
            "FirstPeakOcticPairedReciprocal": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h0.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h1.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h10.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h2.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h3.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h4.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h5.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h6.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h7.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h8.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h9.eq_1": 3,
            },
            "FirstPeakOcticParity": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.inputAt.congr_simp": 3,
            },
        }),
    "PeakTieSpecializeAudit6346483cf380": (
        "d2c6c9f2201e0a5f69fdd20b811c2a3f9131c6970789c59d43c95b90f3c27570", {
            "FirstPeakPoleLayerMap": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.drift.eq_1": 3,
            },
            "FirstPeakTenthVerticalProgram": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.drift.eq_1": 3,
            },
        }),
    "PeakFifthPoleAudit3bd393492bb9": (
        "6d4ff9048c83db91ad37f00f50f7c947c94402e0b2647f6dc48f4eb222e87e13", {
            "FirstPeakLayerRead": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.entry.congr_simp": 3,
            },
        }),
    "PoleRatioRealAudit21253a61d984": (
        "b02054068e57f4928d0aec46c495e026ff4d29e9fcc4d589466f116a1881a4f2", {
            "FirstPoleFreeSigns": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.restrictResidue.congr_simp": 3,
            },
        }),
    "SecondPoleAuditf7a38c4f3f7c66": (
        "6d8a07b6cd3c6cd5c9a5640fe76f0d7878b6e5f1a1bbae1b837ad75825a5ffa8", {
            "SecondPoleLinkPeakForce": {
                "MultiplicationBudget.BReflection.GeometricMass.rat.eq_1": 3,
            },
        }),
    "PeakTiedScaleAudita48d001bb9cd": (
        "d35e72ae2967f0c3371e793ef7aa73111be8de40f85df187ecffdd40367875d3", {
            "FirstPeakTenthPhysical": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.inputAt.congr_simp": 3,
            },
        }),
    "SecondPoleAudit93f88d42fdd236": (
        "52b1986fbd6f2ea03185a2fb4623e12902065110ce8362245de4ed383a471360", {
            "SecondPoleLinkPeakDirectionFHeads": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.clearVec.eq_1": 1,
            },
            "SecondPoleLinkPeakDirectionSElim": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.clearVec.eq_1": 1,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.uDeg.eq_1": 0,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.useU.eq_1": 0,
            },
            "SecondPoleLinkPeakDirectionTDescent": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.uDeg.eq_1": 0,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.useU.eq_1": 0,
            },
        }),
    "SecondPoleAudit1200a9e182832e": (
        "4b83d792d44566bc9ef8bf53cbb2904c55072019a1c038abc09d9829ea00f869", {
            "SecondPoleLinkPeakDirectionDeterminant": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.liftTerm.eq_1": 3,
            },
            "SecondPoleLinkPeakDirectionLayer": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.liftTerm.eq_1": 3,
            },
            "SecondPoleLinkPeakDirectionAxisR": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.readPoly.eq_1": 1,
            },
            "SecondPoleLinkPeakDirectionAxisS": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.readPoly.eq_1": 1,
            },
        }),
    "SecondPoleAuditee05f6b8be5f89": (
        "72d83869f3768cfe5bd3dc7aad6bcb765c05aaa15a0893a75e876f47c7da3252", {
            "SecondPoleLinkPeakDirectionCParts": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.readPoly.eq_1": 1,
            },
            "SecondPoleLinkPeakDirectionRPrior": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.readPoly.eq_1": 1,
            },
            "SecondPoleLinkPeakDirectionRDone": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.uDeg.eq_1": 0,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.useU.eq_1": 0,
            },
            "SecondPoleLinkPeakDirectionSection": {
                "MultiplicationBudget.BRowBridge.lOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.pOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.vOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.wOf.eq_1": 3,
            },
        }),
    "PeakAxesQuarticAuditade234dfc73f": (
        "f085b4ef5f8797ab464c92fe5277c49075f25e1bcef72770ab609e11202cfff8", {
            "FirstPeakTenthQuarticFrame": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.entry.congr_simp": 3,
            },
            "FirstPeakThinSystem": {
                "MF25.ReflectionSixthPacket.Source.Division.W.eq_1": 3,
            },
        }),
    "PoleTiedFacesPartsdec755c70167": (
        "55ac31425d158a494e1299e34a39244301b00a96fdd85869599f2f91dcfb9a46", {
            "FirstPoleTiedTestB": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
        }),
    "PoleTiedFacesParts77159a4e08f7": (
        "aad8e0e71a4961f3bb13799515e2434465964490cc3bceb0abf2c182554fec63", {
            "FirstPoleTiedCellsQG00": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
            "FirstPoleTiedCellsQG01": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
            "FirstPoleTiedCellsQG02": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
            "FirstPoleTiedCellsQG03": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
        }),
    "PoleTiedFacesPartsa053650bef3b": (
        "a97c343f493dd9cb01cca242c6af1d55fcb9dbc8832067f8f0659bbc41393a30", {
            "FirstPoleTiedAmbient": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
            "FirstPoleTiedBig": {
                "MultiplicationBudget.BReflection.strictPair.eq_1": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_2": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_3": 0,
                "MultiplicationBudget.BReflection.strictPair.eq_4": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_2": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_3": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.eq_def": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.unpackSPoly.match_1.congr_eq_2": 0,
            },
        }),
    "SecondPoleAudit114c7c92ddc103": (
        "3c9cf6bf04f06bf7581ca602d043dabffdd6fc00fb78f23cb83fde13d41f6a41", {
            "SecondPoleLinkPeakExtraOcticCast0": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.sample.eq_1": 3,
            },
            "SecondPoleLinkPeakExtraOcticCast2": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.sample.eq_1": 3,
            },
        }),
    "SecondPoleAudit9b3efe27c5207e": (
        "bf3132ae25cc1041880b2dd75f6601eaaba872304c5872a1b0b7b42f07d921cf", {
            "SecondPoleLinkPeakExtraOcticCast1": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.sample.eq_1": 3,
            },
            "SecondPoleLinkPeakExtraOcticFactorsB": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.sample.eq_1": 3,
            },
            "SecondPoleLinkPeakDirectionRead": {
                "MultiplicationBudget.BRowBridge.secBeta.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secC.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secD.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secQuot.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secR.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secRsub.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secS.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secV.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secW.eq_1": 3,
            },
        }),
    "SecondPoleAuditd64cc1a0464cab": (
        "91c4119dcd2db33f35732569d06d93cad0e27c4e8319965c8f5eb7f315f95e5b", {
            "SecondPoleLinkJetMath": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.cubicR.eq_1": 0,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.cubicS.eq_1": 1,
            },
        }),
    "SecondPoleAudit16923bbdd22f87": (
        "f1abe8512c809bb5334538d18d8d3f2d48dab37a2f627fa0edb43234ced2b537", {
            "SecondPoleLinkPeakUpperSecond": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.cubicR.eq_1": 0,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.cubicS.eq_1": 1,
            },
        }),
    "RowSpecializationAudite82f5dcd53fa": (
        "95f2e58c56ad053b1d0f5d991bf676b646faacc13112cfb2613f327c62516e40", {
            "BRowScheme": {
                "MultiplicationBudget.BRowBridge.secBeta.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secRsub.eq_1": 3,
            },
        }),
    "RowSpecializationAudit32733435ba7c": (
        "7e6fe15ebafebe8557bb2794fd561b13e6dbe245b0abcf9a23b204a3d5d88413", {
            "BRowPack": {
                "MultiplicationBudget.BRowBridge.secC.eq_1": 3,
            },
            "BRowReadInputs": {
                "MultiplicationBudget.BRowBridge.secW.eq_1": 3,
            },
        }),
    "PeakLayerApplyAuditebe0a4af6df5": (
        "732359b09238ac046e9c02f01e8a06d62672be76fe61d2c12d781267e9c3a075", {
            "FirstPeakLayerApply": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.restrictResidue.congr_simp": 3,
                "MultiplicationBudget.StagesB.dst₁.eq_1": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer.family.eq_1": 3,
            },
        }),
    "SecondPoleAudit7795961ee0123d": (
        "20648b3b0aa5c276565f617de9f051ef9ffa7dcaf6f29d23ce956e04751391a9", {
            "SecondPoleLinkPeakEightSampling": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.raw4.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.raw7.eq_1": 3,
            },
            "SecondPoleLinkPeakEightSystem": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.raw4.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.raw7.eq_1": 3,
            },
            "SecondPoleLinkPeakFinalOriginal": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.shiftColumn.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.shiftCross.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.shiftNext.eq_1": 3,
            },
            "SecondPoleLinkShiftTCoeff": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.shiftNext.eq_1": 3,
            },
            "SecondPoleLinkPeakScaledRows": {
                "MultiplicationBudget.BRowBridge.finiteHighTriple.eq_1": 3,
            },
            "SecondPoleLinkShiftHighRead": {
                "MultiplicationBudget.BRowBridge.finiteLowT.eq_1": 3,
            },
            "SecondPoleLinkPeakTenTransport": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.system.eq_1": 3,
            },
            "SecondPoleLinkPeakEightDepthHeads": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Final.termL3.eq_1": 3,
            },
        }),
    "SecondPoleAudit1727c8883de782": (
        "adb4e87f52838cbb64b9d9f01aefa2d03f5c029b5b4cae86568ec965c59cbe77", {
            "SecondPoleLinkShiftSeven": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.shiftColumn.eq_1": 3,
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.shiftCross.eq_1": 3,
            },
        }),
    "PeakTenthShiftAuditdccb64494313": (
        "111eb2c5702e22c01bfe85e8bd47a713295b333f849c97d301812e6650241433", {
            "FirstPeakPoleLayerLabels": {
                "MultiplicationBudget.BRowBridge.lOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.pOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secD.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secQuot.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secR.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secV.eq_1": 3,
                "MultiplicationBudget.BRowBridge.vOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.wOf.eq_1": 3,
            },
            "FirstPeakOcticMiddleAdic": {
                "MultiplicationBudget.StagesB.dst₁.eq_1": 0,
            },
            "FirstPeakTenthQuarticRelations": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Rescaled.low.eq_1": 3,
            },
        }),
    "PeakThinTableAudit799a4ad4bf19": (
        "1dc8aa5c2972f0518a73c0f36658ba3d885f579c6b6882bc800f3ca2cab39cf3", {
            "FirstPeakThinTable": {
                "MF25.ReflectionSixthPacket.Source.Calc.check.eq_1": 3,
            },
        }),
    "PeakHighTenthAudit18ff22f0ff41": (
        "1acc2f206b5ff8e1c7a3f7bda13805a2ff9748141ba772183edbf884fef16b21", {
            "FirstPeakTenthQuarticMap": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Rescaled.low.eq_1": 3,
            },
            "FirstPeakTenthFiniteTest": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.system.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.dilate.eq_1": 3,
            },
        }),
    "PeakHighTenthAuditab66d46f7486": (
        "fad29847ab59ee32cdf40b5d1f08afc90d91de0dfb0d2caf855e43c4a01dc587", {
            "FirstPeakPoleLayerObservation": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.dilate.eq_1": 3,
            },
        }),
    "SecondPoleAuditf5f92182904f75": (
        "ade3c2381efc6c17a5e9136b84d9e92898bc48072aae32bf5df2f98bc727f952", {
            "SecondPoleLinkPeakEightRegions": {
                "MultiplicationBudget.BReflection.Semilinear.OcticFrame.point.eq_1": 3,
            },
        }),
    "SecondPoleAudit5490b1e6f28ef1": (
        "f691d6082f9a500d8506c666a4248216f0a372ad88ddf0882604256854c502d8", {
            "SecondPoleLinkPeakEightTangent": {
                "MultiplicationBudget.BReflection.Semilinear.OcticFrame.point.eq_1": 3,
            },
            "SecondPoleLinkPeakEightPoleLong": {
                "MultiplicationBudget.BReflection.Semilinear.OcticFrame.point.eq_1": 3,
            },
        }),
    "SixthParityAudit1f5b353e5020": (
        "58f72333f6f22abd5571fb9bcb532b972e3049e45e298decd402dfc4b328d98e", {
            "SixthBranchParity": {
                "MF25.ReflectionSixthPacket.Dilation.scaledInputs.eq_1": 3,
            },
        }),
    "PeakQuarticLift36Auditcc4d4e8f46ca": (
        "7296a5fb8cd329ee4376874d85286053a6c68be4df5d77423a66f3221cbfc1e5", {
            "FirstPeakThinPsiExact": {
                "MF25.ReflectionSixthPacket.Dilation.scaledInputs.eq_1": 3,
            },
            "FirstPeakThinPsiActual": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.entry.congr_simp": 3,
            },
            "FirstPeakTenthQuarticLift": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.stub.eq_1": 3,
            },
            "FirstPeakThinActual": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.stub.eq_1": 3,
            },
        }),
    "PeakProjection37Audit53b09dfe829c": (
        "9b185f8b936701b67f5e8490c38f7d6b504b86ada220240ac1887b3dbed529fe", {
            "FirstPeakOcticForceEstimate": {
                "MF25.ReflectionSixthPacket.Source.Division.W.eq_1": 3,
            },
            "FirstPeakOcticMidSection": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid.R.eq_1": 3,
                "MultiplicationBudget.BRowBridge.lOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.pOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secD.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secQuot.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secR.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secV.eq_1": 3,
                "MultiplicationBudget.BRowBridge.vOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.wOf.eq_1": 3,
            },
        }),
    "PeakJetSamplesAudit775facbb527a": (
        "8b75c80c149478db2899932cfea5e83d8851933fab1ce730365c2e75b930b9a1", {
            "FirstPeakOcticJetExpansion": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer.family.eq_1": 3,
            },
        }),
    "PeakJetSamplesAudit9000281c6ad3": (
        "01c2b7556b1284d4e65aff54d1125b918fecf66376c7d8a6aafd01970b9c0c9b", {
            "FirstPeakOcticJetEquation": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.R.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_10": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_11": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_12": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_2": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_3": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_4": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_5": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_6": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_7": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_8": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_9": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_def": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_10": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_11": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_12": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_2": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_3": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_4": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_5": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_6": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_7": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_8": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_9": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.line.eq_1": 3,
                "MultiplicationBudget.BRowBridge.lOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.pOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secD.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secQuot.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secR.eq_1": 3,
                "MultiplicationBudget.BRowBridge.secV.eq_1": 3,
                "MultiplicationBudget.BRowBridge.vOf.eq_1": 3,
                "MultiplicationBudget.BRowBridge.wOf.eq_1": 3,
            },
        }),
    "PeakJetSamplesAudit3ee39cdeae43": (
        "0fa3c7b255f221b948a63b208a4ebd6a6f947eb2a0910b24010a3dd98f4c8a42", {
            "FirstPeakOcticJetLast": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.R.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_10": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_11": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_12": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_2": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_3": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_4": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_5": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_6": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_7": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_8": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_9": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.eq_def": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_1": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_10": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_11": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_12": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_2": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_3": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_4": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_5": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_6": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_7": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_8": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.eqn.match_1.congr_eq_9": 0,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.line.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.principal.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h10.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h8.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h9.eq_1": 3,
            },
            "FirstPeakOcticJetLow": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.principal.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h5.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h6.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h7.eq_1": 3,
            },
        }),
    "PeakJetSamplesAudita933caf3993d": (
        "e39e77990c0a685ae9fd3509bc5ea8eed00479ead9ae61dcfe00e21d3068996a", {
            "FirstPeakOcticJetHigh": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet.principal.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h0.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h1.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h2.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h3.eq_1": 3,
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired.h4.eq_1": 3,
            },
        }),
    "PeakProjection38Audita790eb70e553": (
        "476decfbb44606efc2cef7509660a19c0578bc37395c6c487b915ea4f1b0b771", {
            "FirstPeakOcticMidDense": {
                "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid.R.eq_1": 3,
            },
        }),
    "SecondPoleAuditdf8ba5d139ec49": (
        "20e51c8e23ecec76033b582098cd674fa473929b07dbe473d760b678bd69a7f6", {
            "SecondPoleLinkPeakExtraFinalMixed": {
                "MultiplicationBudget.BReflection.Semilinear.SecondPole.Final.termL3.eq_1": 3,
            },
        }),
}
POLE_NAMES = {name for _,signature in POLE_REPORTS.values()
              for row in signature.values() for name in row}
POLE_HASHES = {h: tag for tag, (h, _) in POLE_REPORTS.items()}


def check_pole_signatures(entries, raw, tag=None):
    found = [d for d in entries if d["name"] in POLE_NAMES]
    h = digest(raw)
    if not found and tag not in POLE_REPORTS and h not in POLE_HASHES:
        return
    if tag is None:
        tag = POLE_HASHES.get(h)
    require(tag in POLE_REPORTS and POLE_REPORTS[tag][0] == h, "pole audit location")
    signature = POLE_REPORTS[tag][1]
    required = {(m, eq): ["propext", "Classical.choice", "Quot.sound"][:count]
                for m, names in signature.items() for eq, count in names.items()}
    require(len(found) == len(required) and
            {(d["module"], d["name"]): d["axioms"] for d in found} == required and
            all(d.get("theorem") is True and "line" in d and d["line"] is None for d in found),
            "pole equation signature")


def validate_audit(text, counts, client=None):
    clean(text, "audit")
    labels = re.findall(r"^MODULE (\S+) (\d+)$", text, re.M)
    require(len(labels) == len(counts) and {k: int(v) for k, v in labels} == counts,
            "audit module list")
    entries = [json.loads(s[5:]) for s in text.splitlines() if s.startswith("DECL ")]
    require(Counter(d["module"] for d in entries) == Counter(counts), "declaration count")
    require(all(d["module"] in counts for d in entries), "extra module")
    check_pole_signatures(entries, text.encode(), client)
    named = Counter(x["name"] for x in entries)
    require(len({(x["module"], x["name"]) for x in entries}) == len(entries),
            "duplicate declaration in one module")
    # Some imports synthesize an equation theorem for a common definition
    # independently. Only unnamed source locations on these rows may recur.
    repeated = {n for n,c in named.items() if c > 1}
    if SEVENTH in named or {"QuarterRankRowsM", "QuarterRankRowsH"} <= counts.keys():
        pair = [x for x in entries if x["name"] == SEVENTH]
        require(digest(text.encode()) == SEVENTH_DIGEST and len(pair) == 2 and
                {x["module"] for x in pair} == {"QuarterRankRowsM", "QuarterRankRowsH"} and
                all(x.get("theorem") is True and "line" in x and x["line"] is None
                    and x["axioms"] == ["propext"] for x in pair), "seventh equation")
    if ELL in named or {"SixthPacketFirstShape", "SixthPacketDeepShape"} <= counts.keys():
        pair = [x for x in entries if x["name"] == ELL]
        require(digest(text.encode()) == ELL_DIGEST and len(pair) == 2 and
                {x["module"] for x in pair} == {"SixthPacketFirstShape", "SixthPacketDeepShape"} and
                all(x.get("theorem") is True and "line" in x and x["line"] is None
                    and x["axioms"] == ["propext", "Classical.choice", "Quot.sound"] for x in pair), "shared jet equation")
    divisions = {"SixthBranchTransform", "SixthBranchNatural"}
    if not DIVISION_FIELDS.isdisjoint(named) or divisions <= counts.keys():
        require(digest(text.encode()) == DIVISION_DIGEST, "division transcript")
        for field in DIVISION_FIELDS:
            pair = [x for x in entries if x["name"] == field]
            require(len(pair) == 2 and {x["module"] for x in pair} == divisions and
                    all(x.get("theorem") is True and "line" in x and x["line"] is None and
                        x["axioms"] == ["propext", "Classical.choice", "Quot.sound"] for x in pair),
                    "shared division equation")
    inputs = {"SixthBranchSpecialize", "SixthBranchCandidates"}
    if ACTUAL in repeated or inputs <= counts.keys():
        pair = [x for x in entries if x["name"] == ACTUAL]
        require(digest(text.encode()) == ACTUAL_DIGEST and len(pair) == 2 and
                {x["module"] for x in pair} == inputs and
                all(x.get("theorem") is True and "line" in x and x["line"] is None and
                    x["axioms"] == ["propext", "Classical.choice", "Quot.sound"] for x in pair),
                "shared evaluation equation")
    others = repeated - POLE_NAMES - DIVISION_FIELDS - {SEVENTH, ELL, ACTUAL}
    for d in entries:
        if d["name"] in others:
            require(d["module"].startswith("FirstRank.") and d["theorem"] is True
                    and "line" in d and d["line"] is None and d["axioms"] == ["propext"]
                    and re.fullmatch(r"MultiplicationBudget\.BReflection\.FirstRank\.row(?:[0-9]|1[0-3])\.eq_1",
                                     d["name"]), "conflicting declaration")
    declared = [(x["name"], sorted(x["axioms"])) for x in entries]
    lines = re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                       text, re.M)
    printed = [(name, sorted(a.strip() for a in axioms.split(",") if a.strip())) for name, axioms in lines]
    require(printed == declared, "incomplete or misordered axiom report")
    require(all(set(v) <= ALLOWED and len(set(v)) == len(v) for _,v in printed), "unexpected axiom")
    # Shared generated names are never eligible as named claims.
    return {x["name"]: (x["module"], set(x["axioms"])) for x in entries
            if x["theorem"] and x["name"] not in repeated}


def spells_claim(text, name):
    # A namespace prefix may be supplied by the surrounding section.
    parts = name.split(".")
    suffixes = {".".join(parts[i:]) for i in range(len(parts))}
    return any(label in suffixes for label in
               re.findall(r"\b(?:lemma|theorem)\s+([^\s(:]+)(?=\s|\(|:)", text))


def validate_kernel(text, modules):
    clean(text, "kernel")
    names = re.findall(r"^replaying (\S+)$", text, re.M)
    require(sorted(names) == sorted(modules), "kernel target list")


def graph_order(graph, targets):
    indeps = set(targets)
    done = set()
    outside = set()
    for mod in targets:
        require(mod in graph and mod not in done, "graph module")
        for dep in graph[mod]:
            if dep in indeps:
                require(dep in done, "import order")
            else:
                outside.add(dep)
        done.add(mod)
    visited = set()
    while outside:
        mod = outside.pop()
        require(mod not in indeps, "graph target in exterior closure")
        if mod not in visited:
            visited.add(mod)
            outside.update(graph[mod])


def validate_method(evidence, name, info, raw):
    if info.get("method") == "Lean.Kernel.Environment.replay graph":
        order = info["modules"]
        require(2 <= len(order) <= 64 and len(order) == len(set(order)) and
                set(order) == set(info["objects"]), name + " graph targets")
        require(name == "Graph_" + digest("|".join(order).encode())[:24], name)
        require(raw.decode().splitlines() == ["replaying " + m for m in order], name)
        require(info["checker"] == digest(normalized(evidence / "GraphReplay.lean")) ==
                "8265c8f945773e397f131fb853531340625a6fa8fcc75d06821da30863fb8e8a", name)
        require(info["lean"] == "9f17e82cc15a9b041196ed12899cee65db0791847a3777fbe1953d1aebaf7c9c", name + " checker runtime")
        require(info["checker_object"] == "76ce36adce4033272a401fc6e316826b2ae1d7e48ea0d6213e85acf07b316118",
                name + " checker module")
    elif info.get("method") == "LeanChecker.replayFromImports sequential":
        order = info["modules"]
        require(2 <= len(order) <= 4 and len(order) == len(set(order)) and
                set(order) == set(info["objects"]), name + " independent group")
        require(name == "Sequential_" + digest("|".join(order).encode())[:24], name)
        require(raw.decode().splitlines() == ["replaying " + m for m in order], name)
        require(info["checker"] == digest(normalized(evidence / "ExactReplayGroup.lean")) ==
                "3375f089aa5bb53147b3b254486a0e07ddfd42040f5517e25f3dc0b875fc7698", name)
    elif info.get("method") == "LeanChecker.replayFromImports":
        require(len(info["objects"]) == 1, name + " independent target")
        require(raw.decode().splitlines() == ["replaying " + next(iter(info["objects"]))], name)
        require(info["checker"] == digest(normalized(evidence / "ExactReplay.lean")) ==
                "75211b0b77a953167cb25da51c23599995954ba08a9ffceee1fc7d10fe7e6a70", name)
    else:
        require(info["method"] == "leanchecker -v", name + " checker method")


def verify_history(repo, info, name, row):
    for k in ("receipt", "object", "source"):
        require(re.fullmatch(r"[0-9a-f]{64}", row[k]), name + " receipt")
    require(row["object"] == info["object"] and row["source"] == info["compiled_source"], name)
    if row["kind"] == "shift":
        shared = repo / "MonographV2/Shift/Evidence"
        checks = loads(shared / "manifest.json")["checks"]
        target = "Sextic" if name.startswith("Ch3Shift.") else "Shift"
        expected = {
            "Shift": "e0820ae1908a1720db638fdb6969e33fcf423f1d7c5d8ef864f4e7bf5cae9df7",
            "Sextic": "8643ca61a076fd71379f4fd3bca2deb0328666ac479d682d936bc65bd4190a15",
        }
        require([k for k, g in checks.items() if name in g["objects"]] == [target], name + " replay group")
        group = checks[target]
        old = normalized(shared / "Kernels" / (target + ".txt"))
        require(digest(old) == row["receipt"] == group["log"] == expected[target], name + " shared replay")
        require(group["exit"] == 0 and group["objects"][name] == row["object"], name + " replay")
        validate_kernel(old.decode(), group["objects"])
    elif row["kind"] == "prior":
        transcript = normalized(HERE / "Evidence/Prior" / (name + ".txt"))
        require(digest(transcript) == row["log"], name + " prior transcript")
        clean(transcript.decode(), name + " prior")
        if row.get("paired"):
            header = normalized(HERE / "Evidence/Prior" / (name + ".receipt.txt"))
            output = normalized(HERE / "Evidence/Prior" / (name + ".compiler.txt"))
            require(row["receipt"] == digest(header) and row["compiler"] == digest(output),
                    name + " paired receipt")
            pairs = [line.split(None, 1) for line in header.decode().splitlines()]
            hashes = {v[0] for v in pairs if len(v) == 2}
            require({row[k] for k in ("source", "object", "compiler", "log")} <= hashes,
                    name + " historical source, object or log")
            require(transcript.decode().splitlines() in ([], ["replaying "+name]),
                    name + " original transcript")
            clean(output.decode(), name + " historical compiler")
        if row["verbose"]:
            validate_kernel(transcript.decode(), [name])
            require("CHECKER_EXIT=0" in transcript.decode(), name + " prior exit")
    else:
        require(row["kind"] in {"stage", "library"}, name + " unknown history")


def check_019(repo, text):
    import lzma
    blob = (repo / "Monograph/ABC/ReviewB/bases.json.xz").read_bytes()
    archive = digest(blob)
    require(archive == "cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425", "ReviewB source")
    group, name, buf = json.loads(lzma.decompress(blob))[19][:3]
    original = digest(buf.encode())
    require(original == "3d9d76f0c22854efd9f13b9361a724bb47fc8b5ae032acf3f13b9f7ec8c1accb", "system 19")
    require((group, name) == ("reflection_balanced_complete", "main"), "chart 19")
    names, p, polys = buf.split("\n", 2)
    require((names, p) == ("d,x,f,h,v,u,t,s,r,c", "31"), "variables 19")
    names = names.split(",")
    polys = [word.strip() for word in polys.split(",") if word.strip()]
    matches = re.findall(r"(?m)^def orig : List ℕ := \[([^\]]+)\]$", text)
    require(len(matches) == 1, "one designated list of originals")
    nums = [q.strip() for q in matches[0].split(",")]
    require(len(nums) == len(polys) == 11, "all eleven rows")
    lengths = []
    for literal, poly in zip(nums, polys):
        require(re.fullmatch(r"0x[0-9a-f]+", literal), "packed input")
        n = int(literal, 16)
        decoded = {}
        last = -1
        while n:
            n, term = divmod(n, 2**80)
            key, coeff = divmod(term, 2**14)
            require(0 < coeff < 31 and last < key < 2**50, "canonical wide term")
            last = key
            decoded[tuple(key >> (5*i) & 31 for i in range(10))] = coeff
        exact = {}
        for word in poly.split("+"):
            coeff = 1
            powers = [0]*10
            for atom in word.strip().split("*"):
                if atom.isdigit():
                    coeff *= int(atom)
                else:
                    var, _, exp = atom.partition("^")
                    require(var in names and (not exp or exp.isdigit()), "exponents 19")
                    powers[names.index(var)] += int(exp or 1)
            exps = tuple(powers)
            require(exps not in exact and 0 < coeff < 31, "canonical original")
            exact[exps] = coeff
        require(decoded == exact, "system 19 polynomial")
        lengths.append(len(decoded))
    require(sum(lengths) == 1305, "system 19 term count")
    return dict(archive=archive, original=original, lengths=lengths, id=19, variables=names, prime=31)


def check_boundary019(repo, upper, lower):
    def unpack(text, width, count):
        matches = re.findall(r"(?m)^def orig : List ℕ := \[([^\]]+)\]$", text)
        require(len(matches) == 1, "designated generator list")
        words = matches[0].split(",")
        require(len(words) == 11, "eleven boundary generators")
        out = []
        for word in words:
            word = word.strip()
            require(re.fullmatch(r"0x[0-9a-f]+", word), "packed boundary input")
            row = {}
            n = int(word, 16)
            prev = -1
            while n:
                n, term = divmod(n, 1 << width)
                key, coeff = divmod(term, 1 << 14)
                require(prev < key < (1 << (5*count)) and 0 < coeff < 31, "canonical boundary term")
                row[tuple((key >> (5*j)) & 31 for j in range(count))] = coeff
                prev = key
            out.append(row)
        return out

    data = loads(repo / "MonographV2/Finite/Evidence/manifest.json")
    cases = [row for row in data["cases"] if row["index"] == 0]
    require(len(cases) == 1, "source system 000")
    case = cases[0]
    require(case["row_sha256"] == "1835e16aebd6b3b02ed39cb06e9d1ae874e42481fb0e4fb58381d2776b49fc26",
            "system 000 source")
    require(case["variables"] == list("bdfgxtcsr") and case["word_bits"] == 64 and case["prime"] == 31
            and case["endpoint_module"] == "CF000.Final" and set(case["goals"]) == {"1"}, "boundary target")
    main = unpack(upper, 80, 10)
    old = unpack(lower, 64, 9)
    indices = [3, 0, 2, 4, 1, 6, 9, 7, 8]
    wide = []
    for row in old:
        temp = {}
        for exps, val in row.items():
            key = [0]*10
            for src, dst in enumerate(indices):
                key[dst] = exps[src]
            temp[tuple(key)] = val
        wide.append(temp)
    expected = [dict(p) for p in main]
    for i in (1, 2, 3):
        require(all(key[5] in (0, 1) for key in main[i]), "u must enter linearly")
        expected[i] = {key[:5]+(0,)+key[6:]: val for key, val in main[i].items() if key[5]}
    for i, j, factor, shift in [(7, 0, -1, 1), (10, 8, 3, 0), (10, 9, 3, 0)]:
        for expo, coeff in main[j].items():
            key = expo[:-1]+(expo[-1]+shift,)
            expected[i][key] = (expected[i].get(key, 0)+factor*coeff) % 31
            if not expected[i][key]:
                del expected[i][key]
    require(expected == wide, "boundary substitutions and row operations")
    require(sum(map(len, wide)) == 1220, "system 000 term count")
    return dict(system=0, rows=list(map(len, wide)), order=indices, source=case["row_sha256"])


# The two independent clients of FirstSliceMatrix019 both requested the
# equation lemmas of coeffH and restE. FirstSliceJoint019 imports both clients
# (the second via FirstSliceUnit019). Lean checked this joint environment.
# FirstRank.Point and SecondPoleLinkBase independently generated the
# equation for StagesB.src₁. It has no axiom dependencies. Require all
# original records of each client and disallow treating one as a claim.
# These two clients simplify under the same regularity predicate.
# The automatically generated congruence has no source declaration.
EQUATION_CLIENTS = {
    "SixthBranchNatural": ("SixthEquationsAudit8d4f7b10d899", DIVISION_DIGEST),
    "SixthBranchParity": ("SixthParityAudit1f5b353e5020",
        "58f72333f6f22abd5571fb9bcb532b972e3049e45e298decd402dfc4b328d98e"),
    "FirstPoleEscape": ("PoleEscapeAudit83c82252c970",
        "1f700a768000207c225701e0465fbb58759ee4704cca8283429e638c5240c736"),
    "FirstPoleFilter": ("PoleSeriesInspect2725f99f85bd",
        "aaa93fb82d89e2cd2f75d25c2e9a91d907153f24d3b3ed07679993dc50978d52"),
    "FirstRank.Point": ("FirstDVRPlain",
        "980a1b933663830b84512c889e27dcc0333e3b4488af74303415d7ea0ac9b94f"),
    "SecondPoleLinkBase": ("SecondPoleAudit34e8a3537b52b3",
        "767c5e492d9dd9bd74fb5cdf80e3c8e3cc4d130d478f8e231843693bb9b730b2"),
    "FirstSlicePair019": ("FirstSliceUnit019Group",
        "107b1d253f00f314c6b7720e923b5b2c04c520bd7e78217f4127c3b2292859eb"),
    "FirstSliceCover019": ("FirstSliceJoint019Group",
        "384df0a02175d920392e5b851f4e6091860d93827bf9950a7993d0df51ea94fc"),
}
CUT_EQUATIONS = {"MultiplicationBudget.BReflection.TransferWide.System019.Cut." + n + ".eq_1"
             for n in ("coeffH", "restE")}

SRC_EQUATIONS = {"MultiplicationBudget.StagesB.src₁.eq_1"}
REGULAR_CONGRUENCE = {"MultiplicationBudget.BReflection.GeometricMass.regular.congr_simp"}
VECTOR_CASES = {"MF25.ReflectionSixthPacket.Source.Division.vector.match_1.congr_eq_" + str(i)
                for i in range(1, 12)}
VECTOR_EQUATIONS = VECTOR_CASES | {"MF25.ReflectionSixthPacket.Source.Division." + name + ".eq_1"
                                   for name in ("A", "B", "vector")}
EQUATIONS = CUT_EQUATIONS | SRC_EQUATIONS | REGULAR_CONGRUENCE | VECTOR_EQUATIONS


def generated_equations(audit, raw, claims):
    items = [json.loads(s[5:]) for s in raw.decode().splitlines() if s.startswith("DECL ")]
    selected = [x for x in items if x["name"] in EQUATIONS]
    modules = {m for m,(k,_) in EQUATION_CLIENTS.items() if k == audit}
    if not selected and not modules:
        return set()
    require(len(modules) == 1, "unrecognized equation client")
    m = next(iter(modules))
    src = m in {"FirstRank.Point", "SecondPoleLinkBase"}
    congruence = m in {"FirstPoleEscape", "FirstPoleFilter"}
    equations = REGULAR_CONGRUENCE if congruence else (SRC_EQUATIONS if src else CUT_EQUATIONS)
    if m in {"SixthBranchNatural", "SixthBranchParity"}:
        equations = VECTOR_EQUATIONS
    allowed = [] if src else ["propext", "Classical.choice", "Quot.sound"]
    require(all(x["module"] == m and x.get("theorem") is True and "line" in x
                and x["line"] is None and x["axioms"] == ([] if x["name"] in VECTOR_CASES else allowed)
                for x in selected), "equation signature")
    require(len(selected) == len(equations) and {x["name"] for x in selected} == equations, "missing equation")
    require(EQUATIONS.isdisjoint(claims), "generated equation presented as a claim")
    require(digest(raw) == EQUATION_CLIENTS[m][1], "unexpected equation audit")
    return modules


# The numerator was checked independently before the later dependency graph.
# Retain the earlier transcript while counting the object in the graph only.
NUMERATOR = "SixthActualNumeratorSource"
ORIGINAL_RUN = "Imports_" + NUMERATOR
NUMERATOR_GRAPH = "Graph_4d90b250aa4baff56a68fdce"


def extra_replay(evidence, data):
    prior = data.get("supplementary", {})
    if NUMERATOR_GRAPH not in data["checks"]:
        require(not prior, "unexpected supplementary replay")
        return
    require(set(prior) == {ORIGINAL_RUN} and ORIGINAL_RUN not in data["checks"],
            "numerator replay history")
    obj = data["modules"][NUMERATOR]["object"]
    require(data["checks"][NUMERATOR_GRAPH]["objects"].get(NUMERATOR) == obj and
            obj == "5774405c6edac675a85d6d812053e9e4b8d2489997973f05f8fb635b099da774",
            "numerator object")
    saved = prior[ORIGINAL_RUN]
    require(saved["method"] == "LeanChecker.replayFromImports" and
            saved["exit"] == 0 and saved["objects"] == {NUMERATOR: obj},
            "numerator single replay")
    text = normalized(evidence / "Kernels" / (ORIGINAL_RUN + ".txt"))
    require(digest(text) == saved["log"] ==
            "61ac8e6e6e139d44bbe6387e6f516c827b6d138e629126f98dded5985b6b9cd7",
            "numerator transcript")
    validate_kernel(text.decode(), saved["objects"])
    validate_method(evidence, ORIGINAL_RUN, saved, text)


def inventory(data):
    paths = {"Lean/" + file_for(m).as_posix() for m, row in data["modules"].items()
             if row["root"] == "here"}
    paths.update("Evidence/Audits/" + key + ext for key in data["audits"]
                 for ext in (".lean", ".txt"))
    paths.update("Evidence/Kernels/" + key + ".txt"
                 for key in set(data["checks"]) | set(data.get("supplementary", {})))
    return paths


def verify_inventory(data, paths):
    require(inventory(data) == paths, "source and transcript inventory")


def inspect(repo):
    evidence = HERE / "Evidence"
    data = loads(evidence / "manifest.json")
    require(data["lean"] == LEAN and data["mathlib"] == MATHLIB and data["flags"] == FLAGS,
            "toolchain")
    require((repo / LOCK / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1",
            "Lean release")
    pins = {x["name"]: x["rev"] for x in loads(repo / LOCK / "lake-manifest.json")["packages"]}
    require(pins == data["pins"] and pins["mathlib"] == MATHLIB, "Lake lock")
    files = {p.relative_to(HERE).as_posix()
             for area in ("Lean", "Evidence/Audits", "Evidence/Kernels")
             for p in (HERE / area).rglob("*") if p.is_file() and p.suffix in {".lean", ".txt"}}
    verify_inventory(data, files)
    modules, graph, sources = data["modules"], {}, {}
    for name, info in modules.items():
        text = source(repo, name, info).decode()
        sources[name] = text
        imports = list(dict.fromkeys(IMPORT.findall(text)))
        require(imports == info["imports"], name + " imports")
        require(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\bnative_decide\b", text), name)
        require(re.fullmatch(r"[0-9a-f]{64}", info["object"]), name + " object hash")
        if info["root"] in {"here", "finite", "shift"}:
            require(info["exit"] == 0 and digest(info["stdout"].encode()) == info["elaboration"],
                    name + " strict")
            clean(info["stdout"], name)
        graph[name] = [k for k in imports if k.split(".")[0] not in EXTERNAL]
        require(all(k in modules for k in graph[name]), name + " closure")
        require({k: modules[k]["object"] for k in graph[name]} == info["imports_checked"],
                name + " dependency object")
    order = list(TopologicalSorter(graph).static_order())
    visited = set()
    todo = list(data["roots"])
    while todo:
        n = todo.pop()
        if n not in visited:
            require(n in graph, n + " root")
            visited.add(n)
            todo.extend(graph[n])
    require(visited == set(modules), "module outside the closure")
    verified, audited, theorems = set(), {}, {}
    for name, info in data["checks"].items():
        require(name.isidentifier(), name)
        raw = normalized(evidence / "Kernels" / (name + ".txt"))
        require(digest(raw) == info["log"] and info["exit"] == 0, name)
        validate_kernel(raw.decode(), info["objects"])
        validate_method(evidence, name, info, raw)
        if info["method"] == "Lean.Kernel.Environment.replay graph":
            graph_order(graph, info["modules"])
            for m in info["modules"]:
                require(not source(repo, m, modules[m]).lstrip().startswith(b"module"), "multipart target")
        for m, h in info["objects"].items():
            require(m not in verified and modules[m]["object"] == h, m + " replayed object")
            verified.add(m)
    for m, info in data["reused"].items():
        require(m not in verified, m + " repeated replay")
        verify_history(repo, modules[m], m, info)
        verified.add(m)
    require(verified == set(modules), "unverified module")
    extra_replay(evidence, data)
    clients = set()
    for name, info in data["audits"].items():
        require(name.isidentifier(), name)
        raw = normalized(evidence / "Audits" / (name + ".lean"))
        out = normalized(evidence / "Audits" / (name + ".txt"))
        require(info["source"] == digest(raw) and info["log"] == digest(out) and info["exit"] == 0,
                name + " audit hashes")
        require(b"#print axioms" in raw, name + " print command")
        thms = validate_audit(out.decode(), info["counts"], name)
        for m, count in info["counts"].items():
            require(m not in audited or audited[m] == count, m + " conflicting audit")
            audited[m] = count
        clients.update(generated_equations(name, out, data["claims"]))
        for t, value in thms.items():
            if t in EQUATIONS or t in POLE_NAMES:
                continue
            require(t not in theorems or theorems[t] == value, t + " conflicting axiom report")
            theorems[t] = value
    require(POLE_NAMES.isdisjoint(data["claims"]), "equation attributed to a pole client")
    for key, (_, fields) in POLE_REPORTS.items():
        if not set(fields).isdisjoint(modules):
            require(key in data["audits"], "missing pole equation client")
    require(clients == set(modules).intersection(EQUATION_CLIENTS), "client equation coverage")
    require(set(audited) == {m for m, d in modules.items() if d["root"] in {"here", "finite", "shift"}},
            "uninspected module")
    require(sum(audited.values()) == data["declarations"], "declaration total")
    for name, info in data["claims"].items():
        require(theorems.get(name) == (info["module"], set(info["axioms"])), name)
        require(spells_claim(sources[info["module"]], name), name + " source")
    require(len(data["claims"]) > 0, "empty theorem map")
    if "baseline265" in data:
        table = repo / "MonographV2/TransferIndex/Evidence/Index.json"
        require(data["baseline265"] == digest(normalized(table)) ==
                "8e15f49bb5ebf672fe24c4f887b4ef1c97d4a67868c8aafc4f8d1f06a8725f1d", "transfer index")
        for row in loads(table)["systems"]:
            module, name = row["module"], row["theorem"]
            require(data["claims"][name]["module"] == module, name + " original endpoint")
            file = repo / "MonographV2/TransferIndex/Inputs/Batches" / (module.split(".")[-1]+".lean.txt")
            require(digest(normalized(file)) == modules[module]["source"], name + " batch input")
    if "NW019S.Prepare" in modules:
        key = "NW019S.Prepare"
        require(check_019(repo, source(repo, key, modules[key]).decode()) == data["input019"], "exact inputs")
    if "FirstBoundary019" in modules:
        require("CF000.Final" in modules and "CF000.Original" in modules, "old unit certificate")
        values = [source(repo, k, modules[k]).decode() for k in ("NW019S.Prepare", "CF000.Original")]
        require(check_boundary019(repo, *values) == data["boundary019"], "boundary reduction")
    if "FirstResidueAxes" in modules:
        row = data["axes"]
        require(row["rows"] == 37 and row["systems"] == list(range(211, 217)), "six projective systems")
        require(row["checker"] == digest(normalized(HERE / "axes_check.py")), "projective comparison")
        require(row["archive"] == digest((repo / "Monograph/ABC/ReviewB/bases.json.xz").read_bytes()) ==
                "cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425", "ReviewB archive")
    if "SixthPacketFirstShape" in modules and "SixthPacketDeepShape" in modules:
        columns = data["packet_columns"]
        require(columns["checker"] == digest(normalized(HERE / "packet_columns.py")), "initial rows")
        require(columns["generator"] == digest(normalized(repo / "MonographV2/Shift/derive_rows.py")),
                "packet generator")
        require(columns["tests"] == 4, "packet tests")
        for kind, count in (("First", 168), ("Deep", 82)):
            row = columns["charts"][kind]
            require(row["terms"] == count and row["stdout"].endswith(
                f"initial terms {count}\nTwo altered inputs rejected.\n"), kind)
    if "SecondOriginalTerminalLabels" in modules:
        columns = data["terminal_columns"]
        require(columns["terms"] == 34 and columns["tests"] == 4, "terminal coefficient scope")
        require(columns["checker"] == digest(normalized(HERE / "terminal_columns.py")), "terminal script")
        require(columns["generator"] == digest(normalized(repo / "MonographV2/Shift/derive_rows.py")),
                "division generator")
    return data, order


def execute(args, cwd, env):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = p.stdout.decode("utf8", "replace").replace("\r\n", "\n")
    require(p.returncode == 0, (args[0], p.returncode, text[-2000:]))
    clean(text, args[-1])
    return text


def legacy_flags(repo, module, info):
    """Use the declaration syntax of the exact pinned dependency, with kernel trust zero."""
    if info["root"] != "legacy":
        return FLAGS
    home = repo / "Monograph/Legacy4371"
    require(module.startswith("MatrixCertificates."), "unrecognized legacy module")
    require(digest(normalized(home / "lakefile.toml")) ==
            "5bad4b9888452e6d9d671e1ea7a928d256b19f33acd3d37642004c2d85faf0bf",
            "legacy compiler configuration")
    raw = normalized(home / "AUDIT.json")
    require(digest(raw) == "5b6e4fc8b182ed4b970b6568aefeae8a5ea7a50f28c3a9eb2ab0e1c4036d3e89",
            "legacy audit")
    audit = json.loads(raw)
    require(audit["lean"] == LEAN and audit["mathlib"] == MATHLIB and audit["trust"] == 0
            and set(audit["axioms"]) <= ALLOWED and module in audit["replayed"]
            and audit["sha256"][file_for(module).as_posix()] == info["compiled_source"],
            "legacy source or proof configuration " + module)
    return ["-j1", "--trust=0", "-DwarningAsError=true", "-R", "."]


def build(repo, packages, data, order):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(name, None)
    lock = repo / LOCK
    require(LEAN in execute(["lean", "--version"], lock, env), "Lean commit")
    prefix = Path(execute(["lean", "--print-prefix"], lock, env).strip())
    binaries = prefix / "bin"
    with tempfile.TemporaryDirectory(prefix="chapter03-") as tmp:
        dest = Path(tmp)
        libs = [dest]
        for name, pin in data["pins"].items():
            checkout = packages / name
            require(execute(["git", "rev-parse", "HEAD"], checkout, env).strip() == pin, name)
            require(not execute(["git", "status", "--porcelain", "-uno"], checkout, env), name)
            path = checkout / ".lake/build/lib/lean"
            if path.is_dir():
                libs.append(path)
        env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
        for j, m in enumerate(order, 1):
            print(f"{j}/{len(order)} {m}", flush=True)
            src = file_for(m)
            (dest / src).parent.mkdir(exist_ok=True, parents=True)
            (dest / src).write_bytes(source(repo, m, data["modules"][m]))
            options = legacy_flags(repo, m, data["modules"][m])
            execute([binaries / "lean", *options, "-o", src.with_suffix(".olean"), src], dest, env)
        for name, info in data["audits"].items():
            probe = Path(name + "Inspection.lean")
            (dest / probe).write_bytes(normalized(HERE / "Evidence/Audits" / (name + ".lean")))
            text = execute([binaries / "lean", *FLAGS, probe], dest, env)
            fresh = validate_audit(text, info["counts"])
            for goal, claim in data["claims"].items():
                if claim["module"] in info["counts"]:
                    require(fresh.get(goal) == (claim["module"], set(claim["axioms"])), goal)
        ml = packages / "mathlib/.lake/build/lib/lean"
        env["LEAN_PATH"] = os.pathsep.join(map(str, [ml, prefix / "lib/lean", *[x for x in libs if x != ml]]))
        for family in sorted({m.split(".")[0] for m in order}):
            print(f"Replaying {family}", flush=True)
            text = execute([binaries / "leanchecker", "-v", family], dest, env)
            validate_kernel(text, [m for m in order if m.split(".")[0] == family])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parent.parent)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    root = args.repo.resolve()
    meta, ordered = inspect(root)
    print("Verified saved records for", len(ordered), "modules, including", len(meta["reused"]),
          "reused records,", meta["declarations"], "audited declarations and", len(meta["claims"]), "claims.")
    if args.build:
        build(root, (args.packages or root / LOCK / ".lake/packages").resolve(), meta, ordered)
        print("Rebuild and independent replay passed.")
