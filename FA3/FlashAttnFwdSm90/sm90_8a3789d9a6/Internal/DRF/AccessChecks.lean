import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DRF.Summary
import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DLF.Certificate
import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DRF.SoundCore

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.DlfDrf
open FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF
open FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF.SoundCore
open FA_3.FlashAttnFwdSm90.«8a3789d9a6».DLF (ACtx AVal evalAC groupIdxOfTid mkLin)

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF.AccessChecks

/-! ### Canonical terms extracted from `summary.sharedAccesses` -/

def termT5 : SymTerm := match (summary.sharedAccesses[0]!).iters with | [(_, t)] => t | _ => .unknown
def termT32 : SymTerm := match (summary.sharedAccesses[5]!).iters with | [(_, t), _] => t | _ => .unknown

def app2L : SymTerm → SymTerm | .app2 _ l _ => l | _ => .unknown
def app2R : SymTerm → SymTerm | .app2 _ _ r => r | _ => .unknown

def termT1 : SymTerm := app2L (summary.sharedAccesses[4]!).guard
def termT328 : SymTerm := app2L (summary.sharedAccesses[9]!).guard
def termStageG0 : SymTerm := app2R (summary.sharedAccesses[0]!).guard
def termStageG1 : SymTerm := app2R (summary.sharedAccesses[1]!).guard
def termStageGN0 : SymTerm := app2R (summary.sharedAccesses[5]!).guard
def termStageGN1 : SymTerm := app2R (summary.sharedAccesses[6]!).guard

def grpPredOf (gi : Nat) : SymTerm :=
  let idx := match gi with
    | 0 => 4 | 1 => 65 | 2 => 121 | 3 => 177 | 4 => 215
    | 5 => 253 | 6 => 291 | 7 => 329 | _ => 368
  app2R (summary.sharedAccesses[idx]!).guard

def extractWgmmaStage (t : SymTerm) : SymTerm :=
  match t with
  | .app2 _ (.app2 _ (.app2 _ (.app2 _ (.app3 _ s _ _) _) _) _) _ => s
  | _ => .unknown

def stageT7 : SymTerm := app2L (app2L (summary.sharedAccesses[0]!).addr)
def stageT65 : SymTerm := app2L (app2L (summary.sharedAccesses[5]!).addr)
def stageT62 : SymTerm :=
  match (summary.sharedAccesses[11]!).addr with
  | .app3 _ _ (.app2 _ (.app2 _ (.app2 _ (.app2 _ s _) _) _) _) _ => s
  | _ => .unknown
def stageT147 : SymTerm :=
  match (summary.sharedAccesses[39]!).addr with
  | .app3 _ _ (.app2 _ (.app2 _ (.app2 _ (.app2 _ s _) _) _) _) _ => s
  | _ => .unknown
def stageT191 : SymTerm := extractWgmmaStage (summary.sharedAccesses[178]!).addr
def stageT231 : SymTerm := extractWgmmaStage (summary.sharedAccesses[186]!).addr
def stageT229 : SymTerm := extractWgmmaStage (summary.sharedAccesses[193]!).addr
def stageT295 : SymTerm := extractWgmmaStage (summary.sharedAccesses[200]!).addr

def checkTripAndGuards : Bool :=
  ([false, true].all fun isT0 =>
   [false, true].all fun isN1 =>
   [0, 1].all fun nMod2 =>
     if isN1 && nMod2 != 1 then true
     else
       let ctx : ACtx := { isT0 := isT0, isN1 := isN1, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                           hasIter0 := false, hasIter1 := false, nMod4 := nMod2, tidZero := false }
       evalAC ctx termT1 == some (.const (if isT0 then 0 else 1)) &&
       (isT0 || evalAC ctx termT5 == some (mkLin ctx 1 0 0 0 0 0 0))) &&
  ([false, true].all fun isN1 =>
   [0, 1, 2, 3].all fun nMod4 =>
     if isN1 && nMod4 != 1 then true
     else [0, 1].all fun kMod2 => [0, 1, 2, 3].all fun b0Mod4 =>
       if b0Mod4 % 2 != (kMod2 * nMod4) % 2 then true
       else
         let ctx : ACtx := { isT0 := false, isN1 := isN1, hasNMod4 := true, hasKMod2 := true, hasEnd := false,
                             hasIter0 := true, hasIter1 := false,
                             nMod4 := nMod4, kMod2 := kMod2, b0Mod4 := b0Mod4, tidZero := false }
         let s0 := b0Mod4 % 2
         let sL := (b0Mod4 + nMod4 + 3) % 2
         evalAC ctx termT328 == some (.const (if isN1 then 0 else 1)) &&
         (isN1 || evalAC ctx termT32 == some (mkLin ctx 0 1 0 0 0 0 (-1))) &&
         evalAC ctx termStageG0 == some (.const (if s0 == 0 then 1 else 0)) &&
         evalAC ctx termStageG1 == some (.const (if s0 == 1 then 1 else 0)) &&
         evalAC ctx stageT7 == some (.const (s0 : ℤ)) &&
         evalAC ctx stageT191 == some (.const (s0 : ℤ)) &&
         evalAC ctx stageT147 == some (.const (sL : ℤ)) &&
         evalAC ctx stageT295 == some (.const (sL : ℤ))) &&
  ([0, 1].all fun nMod2 =>
   [0, 1, 2, 3].all fun b0Mod4 =>
     if nMod2 == 0 && b0Mod4 % 2 != 0 then true
     else [0, 1, 2, 3].all fun mMod4 =>
       let ctx : ACtx := { isT0 := false, isN1 := false, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                           hasIter0 := true, hasIter1 := true,
                           nMod4 := nMod2, b0Mod4 := b0Mod4, mMod4 := mMod4, tidZero := false }
       let sCur := (b0Mod4 + mMod4) % 2
       let sNext := (b0Mod4 + mMod4 + 1) % 2
       evalAC ctx termStageGN0 == some (.const (if sNext == 0 then 1 else 0)) &&
       evalAC ctx termStageGN1 == some (.const (if sNext == 1 then 1 else 0)) &&
       evalAC ctx stageT65 == some (.const (sNext : ℤ)) &&
       evalAC ctx stageT231 == some (.const (sNext : ℤ)) &&
       evalAC ctx stageT62 == some (.const (sCur : ℤ)) &&
       evalAC ctx stageT229 == some (.const (sCur : ℤ)))

theorem thm_tripAndGuards : checkTripAndGuards = true := by decide +kernel

def checkGrpPreds : Bool :=
  (List.range 9).all fun gi =>
    let pred := grpPredOf gi
    (List.range 384).all fun t =>
      evalPure [] t 0 pred == some (if groupIdxOfTid t == gi then 1 else 0)

theorem thm_grpPreds : checkGrpPreds = true := by decide +kernel

def oAddrs : List SymTerm := (List.range 8).map fun k => (summary.sharedAccesses[207 + k]!).addr
def vtInnerAddrs : List SymTerm :=
  ((List.range 65).filter fun i =>
    let a := summary.sharedAccesses[i]!
    a.group == 0 && a.write && !a.engine && a.iters.length == 2).map fun i => (summary.sharedAccesses[i]!).addr
def vtTailAddrs : List SymTerm :=
  ((List.range 65).filter fun i =>
    let a := summary.sharedAccesses[i]!
    a.group == 0 && a.write && !a.engine && a.iters.length == 1).map fun i => (summary.sharedAccesses[i]!).addr
def vReadInnerAddrs : List SymTerm :=
  ((List.range 65).filter fun i =>
    let a := summary.sharedAccesses[i]!
    a.group == 0 && !a.write && !a.engine && a.iters.length == 2).map fun i => (summary.sharedAccesses[i]!).addr
def vReadTailAddrs : List SymTerm :=
  ((List.range 65).filter fun i =>
    let a := summary.sharedAccesses[i]!
    a.group == 0 && !a.write && !a.engine && a.iters.length == 1).map fun i => (summary.sharedAccesses[i]!).addr
def qReadAddrs : List SymTerm :=
  [ (summary.sharedAccesses[177]!).addr, (summary.sharedAccesses[179]!).addr,
    (summary.sharedAccesses[181]!).addr, (summary.sharedAccesses[183]!).addr ]


theorem thm_vReadIn0 : checkBounds8V [(stageT62, 0)] vReadInnerAddrs 58368 87040 = true := by decide +kernel
theorem thm_vReadIn1 : checkBounds8V [(stageT62, 1)] vReadInnerAddrs 87040 115712 = true := by decide +kernel
theorem thm_vReadTl0 : checkBounds8V [(stageT147, 0)] vReadTailAddrs 58368 87040 = true := by decide +kernel
theorem thm_vReadTl1 : checkBounds8V [(stageT147, 1)] vReadTailAddrs 87040 115712 = true := by decide +kernel

theorem thm_qReadBounds :
    qReadAddrs.all (fun ad => (List.range 256).all fun dt =>
      match evalPure [] (128 + dt) 0 ad with
      | some z => 115712 ≤ z && z + 8192 ≤ 132096
      | none => false) = true := by decide +kernel

inductive AccCls where
  | vWriteHead (s : Nat)
  | kWriteHead (s : Nat)
  | qWriteHead
  | vWriteInner (s : Nat)
  | kWriteInner (s : Nat)
  | vReadInner (gi : Nat)
  | vReadTail (gi : Nat)
  | vtWriteInner (gi subIdx : Nat)
  | vtWriteTail (gi subIdx : Nat)
  | qReadHead (gi : Nat)
  | qReadInner (gi : Nat)
  | kReadHead (gi : Nat)
  | kReadInner (gi : Nat)
  | vtReadInner (gi : Nat)
  | vtReadTail (gi : Nat)
  | oWrite (gi subIdx : Nat)
  | oRead
  deriving BEq

def l0Place (gi : Nat) : Nat :=
  if gi == 0 then 53 else if gi == 1 then 31 else if gi == 3 || gi == 4 then 27 else 26
def l1Place (gi : Nat) : Nat :=
  if gi == 0 then 19 else if gi == 1 then 5 else if gi == 2 then 2
  else if gi == 3 || gi == 5 then 22 else 20
def wg0InnerPl (gi : Nat) : Nat := if gi == 0 then 16 else 4
def wg0TailPl (gi : Nat) : Nat := if gi == 0 then 24 else if gi == 1 then 10 else 7
def consInnerWg1Pl (gi : Nat) : Nat := if gi == 3 || gi == 4 then 32 else 28
def consTailBar1CPl (gi : Nat) : Nat := if gi == 3 || gi == 5 then 83 else 81

def isIters1D (its : List (Nat × SymTerm)) : Bool :=
  match its with | [(0, t)] => symTermEq t termT5 | _ => false

def isIters2D (its : List (Nat × SymTerm)) : Bool :=
  match its with | [(1, t1), (0, t0)] => symTermEq t1 termT32 && symTermEq t0 termT5 | _ => false

def isGuard1D (gi : Nat) (g : SymTerm) : Bool :=
  match g with
  | .app2 (.pbin .and) l r => symTermEq l termT1 && symTermEq r (grpPredOf gi)
  | _ => false

def isGuard2D (gi : Nat) (g : SymTerm) : Bool :=
  match g with
  | .app2 (.pbin .and) l r => symTermEq l termT328 && symTermEq r (grpPredOf gi)
  | _ => false

def isGuardHeadStage (s : Nat) (g : SymTerm) : Bool :=
  match g with
  | .app2 (.pbin .and) l r =>
    isGuard1D 0 l && symTermEq r (if s == 0 then termStageG0 else termStageG1)
  | _ => false

def isGuardInnerStage (s : Nat) (g : SymTerm) : Bool :=
  match g with
  | .app2 (.pbin .and) l r =>
    isGuard2D 0 l && symTermEq r (if s == 0 then termStageGN0 else termStageGN1)
  | _ => false

def classifyAccess (a : SharedAccessSummary) : Option AccCls :=
  let gi := a.group
  if a.doneDelta != 0 then none
  else if gi == 0 && a.write && a.engine && a.parts == 1 then
    if a.bytes == 16384 && isIters1D a.iters && a.syncPath == [53, 17] &&
       isGuard1D 0 a.guard && evalPure [] 0 0 a.addr == some 115712 then
      some .qWriteHead
    else if a.bytes == 28672 && isIters1D a.iters then
      if a.syncPath == [53, 6] && isGuardHeadStage 0 a.guard && evalPure [(stageT7, 0)] 0 0 a.addr == some 58368 then some (.vWriteHead 0)
      else if a.syncPath == [53, 7] && isGuardHeadStage 1 a.guard && evalPure [(stageT7, 1)] 0 0 a.addr == some 87040 then some (.vWriteHead 1)
      else if a.syncPath == [53, 12] && isGuardHeadStage 0 a.guard && evalPure [(stageT7, 0)] 0 0 a.addr == some 132096 then some (.kWriteHead 0)
      else if a.syncPath == [53, 13] && isGuardHeadStage 1 a.guard && evalPure [(stageT7, 1)] 0 0 a.addr == some 160768 then some (.kWriteHead 1)
      else none
    else if a.bytes == 28672 && isIters2D a.iters then
      if a.syncPath == [53, 19, 4] && isGuardInnerStage 0 a.guard && evalPure [(stageT65, 0)] 0 0 a.addr == some 58368 then some (.vWriteInner 0)
      else if a.syncPath == [53, 19, 5] && isGuardInnerStage 1 a.guard && evalPure [(stageT65, 1)] 0 0 a.addr == some 87040 then some (.vWriteInner 1)
      else if a.syncPath == [53, 19, 10] && isGuardInnerStage 0 a.guard && evalPure [(stageT65, 0)] 0 0 a.addr == some 132096 then some (.kWriteInner 0)
      else if a.syncPath == [53, 19, 11] && isGuardInnerStage 1 a.guard && evalPure [(stageT65, 1)] 0 0 a.addr == some 160768 then some (.kWriteInner 1)
      else none
    else none
  else if gi < 3 && !a.engine && a.bytes == 2 && a.parts == 8 then
    if isIters2D a.iters && a.syncPath == [l0Place gi, l1Place gi, wg0InnerPl gi] && isGuard2D gi a.guard then
      if !a.write then
        if vReadInnerAddrs.any (symTermEq a.addr) then some (.vReadInner gi) else none
      else
        match vtInnerAddrs.findIdx? (symTermEq a.addr) with
        | some sub => some (.vtWriteInner gi sub)
        | none => none
    else if isIters1D a.iters && a.syncPath == [l0Place gi, wg0TailPl gi] && isGuard1D gi a.guard then
      if !a.write then
        if vReadTailAddrs.any (symTermEq a.addr) then some (.vReadTail gi) else none
      else
        match vtTailAddrs.findIdx? (symTermEq a.addr) with
        | some sub => some (.vtWriteTail gi sub)
        | none => none
    else none
  else if 3 ≤ gi && gi < 9 && a.write && !a.engine && a.bytes == 2 && a.parts == 8 then
    if isIters1D a.iters && a.syncPath == [l0Place gi, consTailBar1CPl gi] && isGuard1D gi a.guard then
      match oAddrs.findIdx? (symTermEq a.addr) with
      | some sub => some (.oWrite gi sub)
      | none => none
    else none
  else if gi == 7 && !a.write && a.engine && a.bytes == 16384 && a.parts == 2 then
    if isIters1D a.iters && a.syncPath == [26, 86] && a.donePath == [26, 86] &&
       !dSum.hasCopyOpAt 7 [26, 86] && isGuard1D 7 a.guard &&
       evalPure [] 0 0 a.addr == some 0 && evalPure [] 0 1 a.addr == some 16384 then
      some .oRead
    else none
  else if 3 ≤ gi && gi < 9 && !a.write && a.engine && a.parts == 1 && !dSum.hasCopyOpAt gi a.syncPath then
    if a.bytes == 8192 && qReadAddrs.any (symTermEq a.addr) then
      if isIters1D a.iters && isGuard1D gi a.guard && a.donePath == [l0Place gi, 14] then
        match a.syncPath with
        | [p0, p1] => if p0 == l0Place gi && 4 ≤ p1 && p1 ≤ 10 then some (.qReadHead gi) else none
        | _ => none
      else if isIters2D a.iters && isGuard2D gi a.guard && a.donePath == [l0Place gi, l1Place gi, consInnerWg1Pl gi] then
        match a.syncPath with
        | [p0, p1, p2] => if p0 == l0Place gi && p1 == l1Place gi && 1 ≤ p2 && p2 ≤ 9 then some (.qReadInner gi) else none
        | _ => none
      else none
    else if a.bytes == 28672 then
      if isIters1D a.iters && isGuard1D gi a.guard && a.donePath == [l0Place gi, 14] &&
         evalPure [(stageT191, 0)] 0 0 a.addr == some 132096 &&
         evalPure [(stageT191, 1)] 0 0 a.addr == some 160768 then
        match a.syncPath with
        | [p0, p1] => if p0 == l0Place gi && 4 ≤ p1 && p1 ≤ 10 then some (.kReadHead gi) else none
        | _ => none
      else if isIters2D a.iters && isGuard2D gi a.guard && a.donePath == [l0Place gi, l1Place gi, consInnerWg1Pl gi] &&
              evalPure [(stageT231, 0)] 0 0 a.addr == some 132096 &&
              evalPure [(stageT231, 1)] 0 0 a.addr == some 160768 then
        match a.syncPath with
        | [p0, p1, p2] =>
          let lo := if gi ≤ 4 then 3 else 1
          if p0 == l0Place gi && p1 == l1Place gi && lo ≤ p2 && p2 ≤ 9 then some (.kReadInner gi) else none
        | _ => none
      else none
    else if a.bytes == 4096 then
      if isIters2D a.iters && isGuard2D gi a.guard && a.donePath == [l0Place gi, l1Place gi, consInnerWg1Pl gi] &&
         (match evalPure [(stageT229, 0)] 0 0 a.addr, evalPure [(stageT229, 1)] 0 0 a.addr with
          | some z0, some z1 => 1024 ≤ z0 && z0 + 4096 ≤ 29696 && 29696 ≤ z1 && z1 + 4096 ≤ 58368
          | _, _ => false) then
        match a.syncPath with
        | [p0, p1, p2] =>
          let lo := if gi ≤ 4 then 15 else 11
          if p0 == l0Place gi && p1 == l1Place gi && lo ≤ p2 && p2 ≤ 27 then some (.vtReadInner gi) else none
        | _ => none
      else if isIters1D a.iters && isGuard1D gi a.guard &&
              a.donePath == [l0Place gi, if gi == 3 || gi == 5 then 46 else 44] &&
              (match evalPure [(stageT295, 0)] 0 0 a.addr, evalPure [(stageT295, 1)] 0 0 a.addr with
               | some z0, some z1 => 1024 ≤ z0 && z0 + 4096 ≤ 29696 && 29696 ≤ z1 && z1 + 4096 ≤ 58368
               | _, _ => false) then
        match a.syncPath with
        | [p0, p1] =>
          let lo := if gi == 3 || gi == 5 then 26 else 24
          if p0 == l0Place gi && lo ≤ p1 && p1 ≤ 38 then some (.vtReadTail gi) else none
        | _ => none
      else none
    else none
  else none

def checkAllAccesses : Bool :=
  let clss := summary.sharedAccesses.map classifyAccess
  clss.length == 406 &&
  clss.all Option.isSome &&
  (List.range 406).all fun i =>
    match clss[i]! with
    | some (.vtWriteInner g1 s1) =>
      (List.range 406).all fun j =>
        i == j || match clss[j]! with | some (.vtWriteInner g2 s2) => !(g1 == g2 && s1 == s2) | _ => true
    | some (.vtWriteTail g1 s1) =>
      (List.range 406).all fun j =>
        i == j || match clss[j]! with | some (.vtWriteTail g2 s2) => !(g1 == g2 && s1 == s2) | _ => true
    | some (.oWrite g1 s1) =>
      (List.range 406).all fun j =>
        i == j || match clss[j]! with | some (.oWrite g2 s2) => !(g1 == g2 && s1 == s2) | _ => true
    | some (.vWriteHead s1) =>
      (List.range 406).all fun j =>
        i == j || match clss[j]! with | some (.vWriteHead s2) => s1 != s2 | _ => true
    | some (.kWriteHead s1) =>
      (List.range 406).all fun j =>
        i == j || match clss[j]! with | some (.kWriteHead s2) => s1 != s2 | _ => true
    | some .qWriteHead =>
      (List.range 406).all fun j =>
        i == j || match clss[j]! with | some .qWriteHead => false | _ => true
    | some (.vWriteInner s1) =>
      (List.range 406).all fun j =>
        i == j || match clss[j]! with | some (.vWriteInner s2) => s1 != s2 | _ => true
    | some (.kWriteInner s1) =>
      (List.range 406).all fun j =>
        i == j || match clss[j]! with | some (.kWriteInner s2) => s1 != s2 | _ => true
    | _ => true

theorem thm_accesses_all : checkAllAccesses = true := by decide +kernel


theorem thm_guards_noReduce :
    (!hasReduce termT5 && !hasReduce termT32 && summary.sharedAccesses.all (fun a => !hasReduce a.guard)) = true := by decide +kernel

theorem thm_O_disj :
    checkChunksClean [] oAddrs 32 64 0 2048 = true := by decide +kernel
theorem thm_VtIn0_disj :
    checkChunksClean [(stageT62, 0)] vtInnerAddrs 0 32 1024 1792 = true := by decide +kernel
theorem thm_VtIn1_disj :
    checkChunksClean [(stageT62, 1)] vtInnerAddrs 0 32 29696 1792 = true := by decide +kernel
theorem thm_VtTl0_disj :
    checkChunksClean [(stageT147, 0)] vtTailAddrs 0 32 1024 1792 = true := by decide +kernel
theorem thm_VtTl1_disj :
    checkChunksClean [(stageT147, 1)] vtTailAddrs 0 32 29696 1792 = true := by decide +kernel


end FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF.AccessChecks
