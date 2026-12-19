module


@[expose] public section

namespace MoserWorm.Cert

def KR : Nat := 77
def KL : Nat := 75
def NLAB : Nat := 155
def FLOOR : Nat := 24025
def NSPECS : Nat := 356


def wallNorm : Nat → Nat × Int × Int
  | 0 => (394461373, -391044875, -51804252)
  | 1 => (1, 0, -1)
  | 2 => (29, 20, 21)
  | _ => (1616345, 905913, 1338616)

def rayCoeffs : Nat → Nat × Int × Int × Int
  | 0 => (2268060275, 1577845492, 1435171467, 2268060275)
  | _ => (632063428481875, 357347685798549, 476528781050924, 632063428481875)

def rayRhs : Nat → Nat × Int
  | 0 => (1000000, 493733)
  | _ => (1000000, 493287)


inductive PList where
  | nil
  | cons (lbl : Nat) (ix iy : Int) (rest : PList)

def addForce (lbl : Nat) (dx dy : Int) : PList → PList
  | .nil => .cons lbl dx dy .nil
  | .cons i x y rest =>
      if lbl < i then .cons lbl dx dy (.cons i x y rest)
      else if lbl == i then .cons i (x + dx) (y + dy) rest
      else .cons i x y (addForce lbl dx dy rest)

def applyPacked (mult : Int) (acc : PList) : PList → PList
  | .nil => acc
  | .cons lbl ix iy rest => applyPacked mult (addForce lbl (mult * ix) (mult * iy) acc) rest

def getAt (k : Nat) : PList → Int × Int
  | .nil => (0, 0)
  | .cons i x y rest =>
      if i == k then (x, y) else if k < i then (0, 0) else getAt k rest

def sumAllAux (sx sy : Int) : PList → Int × Int
  | .nil => (sx, sy)
  | .cons _ x y rest => sumAllAux (sx + x) (sy + y) rest

def checkBalanced (fs : PList) : Bool :=
  let (sx, sy) := sumAllAux 0 0 fs
  sx == 0 && sy == 0

def collectAsc (loIdx hiIdx : Nat) (px py : Int) : PList → PList
  | .nil => .nil
  | .cons i x y rest =>
      if i < loIdx then collectAsc loIdx hiIdx px py rest
      else if i < hiIdx then
        let px' := px + x
        let py' := py + y
        .cons (i - loIdx + 1) px' py' (collectAsc loIdx hiIdx px' py' rest)
      else .nil

def lastVal (dx dy : Int) : PList → Int × Int
  | .nil => (dx, dy)
  | .cons _ x y rest => lastVal x y rest

def activeRange (loB hiB : Nat) : PList → PList
  | .nil => .nil
  | .cons idx x y .nil =>
      if idx <= hiB then .cons idx x y .nil else .nil
  | .cons idx x y (.cons idx' x' y' rest) =>
      let tail := activeRange loB hiB (.cons idx' x' y' rest)
      if idx <= hiB && loB < idx' then .cons idx x y tail else tail

def normOk (B2 dx dy : Int) : Bool := dx * dx + dy * dy <= B2

def checkOrderedPairs (B2 : Int) : PList → Bool
  | .nil => true
  | .cons _ xi yi rest =>
      let rec inner : PList → Bool
        | .nil => true
        | .cons _ xj yj rs => normOk B2 (xj - xi) (yj - yi) && inner rs
      inner rest && checkOrderedPairs B2 rest

def checkAllSub (B2 tx ty : Int) : PList → Bool
  | .nil => true
  | .cons _ xj yj rest => normOk B2 (tx - xj) (ty - yj) && checkAllSub B2 tx ty rest

def checkAllAdd (B2 ax ay : Int) : PList → Bool
  | .nil => true
  | .cons _ xj yj rest => normOk B2 (ax + xj) (ay + yj) && checkAllAdd B2 ax ay rest

structure IntRow where
  rd : Nat
  irhs : Int
  packed : PList

structure SpecMat where
  md : Nat
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int

structure ConeExp where
  l1 : Nat
  l2 : Nat
  cd : Nat
  c1 : Int
  c2 : Int


structure Row16 (α : Type) where
  e0 : α
  e1 : α
  e2 : α
  e3 : α
  e4 : α
  e5 : α
  e6 : α
  e7 : α
  e8 : α
  e9 : α
  e10 : α
  e11 : α
  e12 : α
  e13 : α
  e14 : α
  e15 : α

def Row16.get {α : Type} (r : Row16 α) (i : Nat) : α :=
  (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then r.e0 else r.e1) else (if i < 3 then r.e2 else r.e3)) else (if i < 6 then (if i < 5 then r.e4 else r.e5) else (if i < 7 then r.e6 else r.e7))) else (if i < 12 then (if i < 10 then (if i < 9 then r.e8 else r.e9) else (if i < 11 then r.e10 else r.e11)) else (if i < 14 then (if i < 13 then r.e12 else r.e13) else (if i < 15 then r.e14 else r.e15))))

structure NormTable where
  r0 : Row16 (Nat × Int × Int)
  r1 : Row16 (Nat × Int × Int)
  r2 : Row16 (Nat × Int × Int)
  r3 : Row16 (Nat × Int × Int)
  r4 : Row16 (Nat × Int × Int)
  r5 : Row16 (Nat × Int × Int)
  r6 : Row16 (Nat × Int × Int)
  r7 : Row16 (Nat × Int × Int)
  r8 : Row16 (Nat × Int × Int)
  r9 : Row16 (Nat × Int × Int)

def NormTable.get (t : NormTable) (idx : Nat) : Nat × Int × Int :=
  (if (idx / 16) < 5 then (if (idx / 16) < 2 then (if (idx / 16) < 1 then t.r0.get (idx % 16) else t.r1.get (idx % 16)) else (if (idx / 16) < 3 then t.r2.get (idx % 16) else (if (idx / 16) < 4 then t.r3.get (idx % 16) else t.r4.get (idx % 16)))) else (if (idx / 16) < 7 then (if (idx / 16) < 6 then t.r5.get (idx % 16) else t.r6.get (idx % 16)) else (if (idx / 16) < 8 then t.r7.get (idx % 16) else (if (idx / 16) < 9 then t.r8.get (idx % 16) else t.r9.get (idx % 16)))))

structure SpecMatTable where
  r0 : Row16 (SpecMat)
  r1 : Row16 (SpecMat)
  r2 : Row16 (SpecMat)
  r3 : Row16 (SpecMat)
  r4 : Row16 (SpecMat)
  r5 : Row16 (SpecMat)
  r6 : Row16 (SpecMat)
  r7 : Row16 (SpecMat)
  r8 : Row16 (SpecMat)
  r9 : Row16 (SpecMat)
  r10 : Row16 (SpecMat)
  r11 : Row16 (SpecMat)
  r12 : Row16 (SpecMat)
  r13 : Row16 (SpecMat)
  r14 : Row16 (SpecMat)
  r15 : Row16 (SpecMat)
  r16 : Row16 (SpecMat)
  r17 : Row16 (SpecMat)
  r18 : Row16 (SpecMat)
  r19 : Row16 (SpecMat)
  r20 : Row16 (SpecMat)
  r21 : Row16 (SpecMat)
  r22 : Row16 (SpecMat)

def SpecMatTable.get (t : SpecMatTable) (idx : Nat) : SpecMat :=
  (if (idx / 16) < 11 then (if (idx / 16) < 5 then (if (idx / 16) < 2 then (if (idx / 16) < 1 then t.r0.get (idx % 16) else t.r1.get (idx % 16)) else (if (idx / 16) < 3 then t.r2.get (idx % 16) else (if (idx / 16) < 4 then t.r3.get (idx % 16) else t.r4.get (idx % 16)))) else (if (idx / 16) < 8 then (if (idx / 16) < 6 then t.r5.get (idx % 16) else (if (idx / 16) < 7 then t.r6.get (idx % 16) else t.r7.get (idx % 16))) else (if (idx / 16) < 9 then t.r8.get (idx % 16) else (if (idx / 16) < 10 then t.r9.get (idx % 16) else t.r10.get (idx % 16))))) else (if (idx / 16) < 17 then (if (idx / 16) < 14 then (if (idx / 16) < 12 then t.r11.get (idx % 16) else (if (idx / 16) < 13 then t.r12.get (idx % 16) else t.r13.get (idx % 16))) else (if (idx / 16) < 15 then t.r14.get (idx % 16) else (if (idx / 16) < 16 then t.r15.get (idx % 16) else t.r16.get (idx % 16)))) else (if (idx / 16) < 20 then (if (idx / 16) < 18 then t.r17.get (idx % 16) else (if (idx / 16) < 19 then t.r18.get (idx % 16) else t.r19.get (idx % 16))) else (if (idx / 16) < 21 then t.r20.get (idx % 16) else (if (idx / 16) < 22 then t.r21.get (idx % 16) else t.r22.get (idx % 16))))))

structure EscapeRowTable where
  r0 : Row16 (IntRow)
  r1 : Row16 (IntRow)
  r2 : Row16 (IntRow)
  r3 : Row16 (IntRow)
  r4 : Row16 (IntRow)
  r5 : Row16 (IntRow)
  r6 : Row16 (IntRow)
  r7 : Row16 (IntRow)
  r8 : Row16 (IntRow)
  r9 : Row16 (IntRow)
  r10 : Row16 (IntRow)
  r11 : Row16 (IntRow)
  r12 : Row16 (IntRow)
  r13 : Row16 (IntRow)
  r14 : Row16 (IntRow)
  r15 : Row16 (IntRow)
  r16 : Row16 (IntRow)
  r17 : Row16 (IntRow)
  r18 : Row16 (IntRow)
  r19 : Row16 (IntRow)
  r20 : Row16 (IntRow)
  r21 : Row16 (IntRow)
  r22 : Row16 (IntRow)
  r23 : Row16 (IntRow)
  r24 : Row16 (IntRow)
  r25 : Row16 (IntRow)
  r26 : Row16 (IntRow)
  r27 : Row16 (IntRow)
  r28 : Row16 (IntRow)
  r29 : Row16 (IntRow)
  r30 : Row16 (IntRow)
  r31 : Row16 (IntRow)
  r32 : Row16 (IntRow)
  r33 : Row16 (IntRow)
  r34 : Row16 (IntRow)
  r35 : Row16 (IntRow)
  r36 : Row16 (IntRow)
  r37 : Row16 (IntRow)
  r38 : Row16 (IntRow)
  r39 : Row16 (IntRow)
  r40 : Row16 (IntRow)
  r41 : Row16 (IntRow)
  r42 : Row16 (IntRow)
  r43 : Row16 (IntRow)
  r44 : Row16 (IntRow)

def EscapeRowTable.get (t : EscapeRowTable) (idx : Nat) : IntRow :=
  (if (idx / 16) < 22 then (if (idx / 16) < 11 then (if (idx / 16) < 5 then (if (idx / 16) < 2 then (if (idx / 16) < 1 then t.r0.get (idx % 16) else t.r1.get (idx % 16)) else (if (idx / 16) < 3 then t.r2.get (idx % 16) else (if (idx / 16) < 4 then t.r3.get (idx % 16) else t.r4.get (idx % 16)))) else (if (idx / 16) < 8 then (if (idx / 16) < 6 then t.r5.get (idx % 16) else (if (idx / 16) < 7 then t.r6.get (idx % 16) else t.r7.get (idx % 16))) else (if (idx / 16) < 9 then t.r8.get (idx % 16) else (if (idx / 16) < 10 then t.r9.get (idx % 16) else t.r10.get (idx % 16))))) else (if (idx / 16) < 16 then (if (idx / 16) < 13 then (if (idx / 16) < 12 then t.r11.get (idx % 16) else t.r12.get (idx % 16)) else (if (idx / 16) < 14 then t.r13.get (idx % 16) else (if (idx / 16) < 15 then t.r14.get (idx % 16) else t.r15.get (idx % 16)))) else (if (idx / 16) < 19 then (if (idx / 16) < 17 then t.r16.get (idx % 16) else (if (idx / 16) < 18 then t.r17.get (idx % 16) else t.r18.get (idx % 16))) else (if (idx / 16) < 20 then t.r19.get (idx % 16) else (if (idx / 16) < 21 then t.r20.get (idx % 16) else t.r21.get (idx % 16)))))) else (if (idx / 16) < 33 then (if (idx / 16) < 27 then (if (idx / 16) < 24 then (if (idx / 16) < 23 then t.r22.get (idx % 16) else t.r23.get (idx % 16)) else (if (idx / 16) < 25 then t.r24.get (idx % 16) else (if (idx / 16) < 26 then t.r25.get (idx % 16) else t.r26.get (idx % 16)))) else (if (idx / 16) < 30 then (if (idx / 16) < 28 then t.r27.get (idx % 16) else (if (idx / 16) < 29 then t.r28.get (idx % 16) else t.r29.get (idx % 16))) else (if (idx / 16) < 31 then t.r30.get (idx % 16) else (if (idx / 16) < 32 then t.r31.get (idx % 16) else t.r32.get (idx % 16))))) else (if (idx / 16) < 39 then (if (idx / 16) < 36 then (if (idx / 16) < 34 then t.r33.get (idx % 16) else (if (idx / 16) < 35 then t.r34.get (idx % 16) else t.r35.get (idx % 16))) else (if (idx / 16) < 37 then t.r36.get (idx % 16) else (if (idx / 16) < 38 then t.r37.get (idx % 16) else t.r38.get (idx % 16)))) else (if (idx / 16) < 42 then (if (idx / 16) < 40 then t.r39.get (idx % 16) else (if (idx / 16) < 41 then t.r40.get (idx % 16) else t.r41.get (idx % 16))) else (if (idx / 16) < 43 then t.r42.get (idx % 16) else (if (idx / 16) < 44 then t.r43.get (idx % 16) else t.r44.get (idx % 16)))))))

structure ERowWitTable where
  r0 : Row16 (ConeExp × ConeExp × ConeExp)
  r1 : Row16 (ConeExp × ConeExp × ConeExp)
  r2 : Row16 (ConeExp × ConeExp × ConeExp)
  r3 : Row16 (ConeExp × ConeExp × ConeExp)
  r4 : Row16 (ConeExp × ConeExp × ConeExp)
  r5 : Row16 (ConeExp × ConeExp × ConeExp)
  r6 : Row16 (ConeExp × ConeExp × ConeExp)
  r7 : Row16 (ConeExp × ConeExp × ConeExp)
  r8 : Row16 (ConeExp × ConeExp × ConeExp)
  r9 : Row16 (ConeExp × ConeExp × ConeExp)
  r10 : Row16 (ConeExp × ConeExp × ConeExp)
  r11 : Row16 (ConeExp × ConeExp × ConeExp)
  r12 : Row16 (ConeExp × ConeExp × ConeExp)
  r13 : Row16 (ConeExp × ConeExp × ConeExp)
  r14 : Row16 (ConeExp × ConeExp × ConeExp)
  r15 : Row16 (ConeExp × ConeExp × ConeExp)
  r16 : Row16 (ConeExp × ConeExp × ConeExp)
  r17 : Row16 (ConeExp × ConeExp × ConeExp)
  r18 : Row16 (ConeExp × ConeExp × ConeExp)
  r19 : Row16 (ConeExp × ConeExp × ConeExp)
  r20 : Row16 (ConeExp × ConeExp × ConeExp)
  r21 : Row16 (ConeExp × ConeExp × ConeExp)
  r22 : Row16 (ConeExp × ConeExp × ConeExp)
  r23 : Row16 (ConeExp × ConeExp × ConeExp)
  r24 : Row16 (ConeExp × ConeExp × ConeExp)
  r25 : Row16 (ConeExp × ConeExp × ConeExp)
  r26 : Row16 (ConeExp × ConeExp × ConeExp)
  r27 : Row16 (ConeExp × ConeExp × ConeExp)
  r28 : Row16 (ConeExp × ConeExp × ConeExp)
  r29 : Row16 (ConeExp × ConeExp × ConeExp)
  r30 : Row16 (ConeExp × ConeExp × ConeExp)
  r31 : Row16 (ConeExp × ConeExp × ConeExp)
  r32 : Row16 (ConeExp × ConeExp × ConeExp)
  r33 : Row16 (ConeExp × ConeExp × ConeExp)
  r34 : Row16 (ConeExp × ConeExp × ConeExp)
  r35 : Row16 (ConeExp × ConeExp × ConeExp)
  r36 : Row16 (ConeExp × ConeExp × ConeExp)
  r37 : Row16 (ConeExp × ConeExp × ConeExp)
  r38 : Row16 (ConeExp × ConeExp × ConeExp)
  r39 : Row16 (ConeExp × ConeExp × ConeExp)
  r40 : Row16 (ConeExp × ConeExp × ConeExp)
  r41 : Row16 (ConeExp × ConeExp × ConeExp)
  r42 : Row16 (ConeExp × ConeExp × ConeExp)
  r43 : Row16 (ConeExp × ConeExp × ConeExp)
  r44 : Row16 (ConeExp × ConeExp × ConeExp)

def ERowWitTable.get (t : ERowWitTable) (idx : Nat) : ConeExp × ConeExp × ConeExp :=
  (if (idx / 16) < 22 then (if (idx / 16) < 11 then (if (idx / 16) < 5 then (if (idx / 16) < 2 then (if (idx / 16) < 1 then t.r0.get (idx % 16) else t.r1.get (idx % 16)) else (if (idx / 16) < 3 then t.r2.get (idx % 16) else (if (idx / 16) < 4 then t.r3.get (idx % 16) else t.r4.get (idx % 16)))) else (if (idx / 16) < 8 then (if (idx / 16) < 6 then t.r5.get (idx % 16) else (if (idx / 16) < 7 then t.r6.get (idx % 16) else t.r7.get (idx % 16))) else (if (idx / 16) < 9 then t.r8.get (idx % 16) else (if (idx / 16) < 10 then t.r9.get (idx % 16) else t.r10.get (idx % 16))))) else (if (idx / 16) < 16 then (if (idx / 16) < 13 then (if (idx / 16) < 12 then t.r11.get (idx % 16) else t.r12.get (idx % 16)) else (if (idx / 16) < 14 then t.r13.get (idx % 16) else (if (idx / 16) < 15 then t.r14.get (idx % 16) else t.r15.get (idx % 16)))) else (if (idx / 16) < 19 then (if (idx / 16) < 17 then t.r16.get (idx % 16) else (if (idx / 16) < 18 then t.r17.get (idx % 16) else t.r18.get (idx % 16))) else (if (idx / 16) < 20 then t.r19.get (idx % 16) else (if (idx / 16) < 21 then t.r20.get (idx % 16) else t.r21.get (idx % 16)))))) else (if (idx / 16) < 33 then (if (idx / 16) < 27 then (if (idx / 16) < 24 then (if (idx / 16) < 23 then t.r22.get (idx % 16) else t.r23.get (idx % 16)) else (if (idx / 16) < 25 then t.r24.get (idx % 16) else (if (idx / 16) < 26 then t.r25.get (idx % 16) else t.r26.get (idx % 16)))) else (if (idx / 16) < 30 then (if (idx / 16) < 28 then t.r27.get (idx % 16) else (if (idx / 16) < 29 then t.r28.get (idx % 16) else t.r29.get (idx % 16))) else (if (idx / 16) < 31 then t.r30.get (idx % 16) else (if (idx / 16) < 32 then t.r31.get (idx % 16) else t.r32.get (idx % 16))))) else (if (idx / 16) < 39 then (if (idx / 16) < 36 then (if (idx / 16) < 34 then t.r33.get (idx % 16) else (if (idx / 16) < 35 then t.r34.get (idx % 16) else t.r35.get (idx % 16))) else (if (idx / 16) < 37 then t.r36.get (idx % 16) else (if (idx / 16) < 38 then t.r37.get (idx % 16) else t.r38.get (idx % 16)))) else (if (idx / 16) < 42 then (if (idx / 16) < 40 then t.r39.get (idx % 16) else (if (idx / 16) < 41 then t.r40.get (idx % 16) else t.r41.get (idx % 16))) else (if (idx / 16) < 43 then t.r42.get (idx % 16) else (if (idx / 16) < 44 then t.r43.get (idx % 16) else t.r44.get (idx % 16)))))))


def checkOrthoMat (M : SpecMat) : Bool :=
  (0 < M.md) &&
  (let d2 : Int := Int.ofNat (M.md * M.md)
   M.m00 * M.m00 + M.m10 * M.m10 == d2 &&
   M.m01 * M.m01 + M.m11 * M.m11 == d2 &&
   M.m00 * M.m01 + M.m10 * M.m11 == 0 &&
   M.m00 * M.m11 - M.m01 * M.m10 == d2)

def checkConeExp (nTbl : NormTable) (M : SpecMat) (wi : Nat) (ce : ConeExp) : Bool :=
  (ce.l1 < NLAB) && (ce.l2 < NLAB) && (0 < ce.cd) && (0 <= ce.c1) && (0 <= ce.c2) &&
  (let (d1, x1, y1) := nTbl.get ce.l1
   let (d2, x2, y2) := nTbl.get ce.l2
   let (dw, wx, wy) := wallNorm wi
   let rhsx := M.m00 * wx + M.m01 * wy
   let rhsy := M.m10 * wx + M.m11 * wy
   let lhsx := ce.c1 * x1 * Int.ofNat d2 + ce.c2 * x2 * Int.ofNat d1
   let lhsy := ce.c1 * y1 * Int.ofNat d2 + ce.c2 * y2 * Int.ofNat d1
   let mdw : Int := Int.ofNat (M.md * dw)
   let cd12 : Int := Int.ofNat (ce.cd * d1 * d2)
   lhsx * mdw == rhsx * cd12 && lhsy * mdw == rhsy * cd12)

def allNatBelow (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allNatBelow k p

def checkPListEqRat (d1 : Nat) (fs1 : PList) (d2 : Nat) (fs2 : PList) : Bool :=
  allNatBelow NLAB fun l =>
    let (x1, y1) := getAt l fs1
    let (x2, y2) := getAt l fs2
    x1 * Int.ofNat d2 == x2 * Int.ofNat d1 && y1 * Int.ofNat d2 == y2 * Int.ofNat d1

def checkPListBounds : PList → Bool
  | .nil => true
  | .cons l _ _ rest => l < NLAB && checkPListBounds rest

def checkERowWitness (nTbl : NormTable) (M : SpecMat) (r : Nat)
    (ce0 ce1 ce2 : ConeExp) (row : IntRow) : Bool :=
  let w2 := if r == 0 then 2 else 3
  (0 < row.rd) && checkPListBounds row.packed &&
  checkOrthoMat M &&
  checkConeExp nTbl M 0 ce0 &&
  checkConeExp nTbl M 1 ce1 &&
  checkConeExp nTbl M w2 ce2 &&
  (let (hd, hn) := rayRhs r
   row.irhs * Int.ofNat hd == hn * Int.ofNat row.rd) &&
  (let (rayD, a0, a1, a2) := rayCoeffs r
   let (d0a, x0a, y0a) := nTbl.get ce0.l1
   let (d0b, x0b, y0b) := nTbl.get ce0.l2
   let (d1a, x1a, y1a) := nTbl.get ce1.l1
   let (d1b, x1b, y1b) := nTbl.get ce1.l2
   let (d2a, x2a, y2a) := nTbl.get ce2.l1
   let (d2b, x2b, y2b) := nTbl.get ce2.l2
   let t0a := rayD * ce0.cd * d0a
   let t0b := rayD * ce0.cd * d0b
   let t1a := rayD * ce1.cd * d1a
   let t1b := rayD * ce1.cd * d1b
   let t2a := rayD * ce2.cd * d2a
   let t2b := rayD * ce2.cd * d2b
   let dLcm := Nat.lcm (Nat.lcm (Nat.lcm t0a t0b) (Nat.lcm t1a t1b)) (Nat.lcm t2a t2b)
   let acc0 := addForce ce0.l1 (a0 * ce0.c1 * Int.ofNat (dLcm / t0a) * x0a)
                               (a0 * ce0.c1 * Int.ofNat (dLcm / t0a) * y0a) .nil
   let acc1 := addForce ce0.l2 (a0 * ce0.c2 * Int.ofNat (dLcm / t0b) * x0b)
                               (a0 * ce0.c2 * Int.ofNat (dLcm / t0b) * y0b) acc0
   let acc2 := addForce ce1.l1 (a1 * ce1.c1 * Int.ofNat (dLcm / t1a) * x1a)
                               (a1 * ce1.c1 * Int.ofNat (dLcm / t1a) * y1a) acc1
   let acc3 := addForce ce1.l2 (a1 * ce1.c2 * Int.ofNat (dLcm / t1b) * x1b)
                               (a1 * ce1.c2 * Int.ofNat (dLcm / t1b) * y1b) acc2
   let acc4 := addForce ce2.l1 (a2 * ce2.c1 * Int.ofNat (dLcm / t2a) * x2a)
                               (a2 * ce2.c1 * Int.ofNat (dLcm / t2a) * y2a) acc3
   let acc5 := addForce ce2.l2 (a2 * ce2.c2 * Int.ofNat (dLcm / t2b) * x2b)
                               (a2 * ce2.c2 * Int.ofNat (dLcm / t2b) * y2b) acc4
   checkPListEqRat dLcm acc5 row.rd row.packed)

def checkNormTable (nTbl : NormTable) : Bool :=
  (nTbl.get 0 == (1, 0, -1)) &&
  (nTbl.get 1 == (1, 0, -1)) &&
  (nTbl.get 2 == (1, 0, 1)) &&
  allNatBelow KR (fun i =>
    let (d, x, y) := nTbl.get (3 + i)
    0 < d && 0 < x && x * x + y * y == Int.ofNat (d * d)) &&
  allNatBelow (KR - 1) (fun i =>
    let (d1, _, y1) := nTbl.get (3 + i)
    let (d2, _, y2) := nTbl.get (3 + i + 1)
    y1 * Int.ofNat d2 < y2 * Int.ofNat d1) &&
  allNatBelow KL (fun j =>
    let (d, x, y) := nTbl.get (3 + KR + j)
    0 < d && x < 0 && x * x + y * y == Int.ofNat (d * d)) &&
  allNatBelow (KL - 1) (fun j =>
    let (d1, _, y1) := nTbl.get (3 + KR + j)
    let (d2, _, y2) := nTbl.get (3 + KR + j + 1)
    y2 * Int.ofNat d1 < y1 * Int.ofNat d2)


def decodeLeafAux : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, bits =>
      if bits == 0 then []
      else
        let tag := bits % 2
        let r1 := bits / 2
        let k := r1 % 32768
        let r2 := r1 / 32768
        if tag == 0 then
          (k, r2 % 262144) :: decodeLeafAux fuel (r2 / 262144)
        else
          (k, r2 % 268435456) :: decodeLeafAux fuel (r2 / 268435456)

def decodeLeaf (bits : Nat) : List (Nat × Nat) := decodeLeafAux 32 bits

def lookupRow (nTbl : NormTable) (eTbl : EscapeRowTable)
    (assign : List (Nat × Nat)) (k : Nat) : Option IntRow :=
  if k < FLOOR then
    let d := k / NLAB
    let p := k % NLAB
    if d == p then none
    else
      let (rd, ix, iy) := nTbl.get d
      some ⟨rd, 0, .cons d ix iy (.cons p (-ix) (-iy) .nil)⟩
  else if k == FLOOR then
    some ⟨1, 0, .cons 1 1 0 (.cons 0 (-1) 0 .nil)⟩
  else
    let eidx := k - FLOOR - 1
    let m := eidx / 2
    let r := eidx % 2
    if assign.contains (m, r) then
      some (eTbl.get eidx)
    else none

def resolveRows (nTbl : NormTable) (eTbl : EscapeRowTable)
    (assign : List (Nat × Nat)) : List (Nat × Nat) → Option (Nat × List (Nat × IntRow))
  | [] => some (1, [])
  | (k, w) :: rest =>
      if w == 0 then none
      else
        match lookupRow nTbl eTbl assign k with
        | none => none
        | some row =>
            if row.rd == 0 then none
            else
              match resolveRows nTbl eTbl assign rest with
              | none => none
              | some (dRest, rRest) => some (Nat.lcm row.rd dRest, (w, row) :: rRest)

def evalResolved (dLeaf : Nat) (acc : PList) (B : Int) : List (Nat × IntRow) → PList × Int
  | [] => (acc, B)
  | (w, row) :: rest =>
      let mult : Int := Int.ofNat (w * (dLeaf / row.rd))
      evalResolved dLeaf (applyPacked mult acc row.packed) (B + mult * row.irhs) rest

def checkSparseLeaf (nTbl : NormTable) (eTbl : EscapeRowTable)
    (assign : List (Nat × Nat)) (lo hi qlo qhi : Nat) (bits : Nat) : Bool :=
  match resolveRows nTbl eTbl assign (decodeLeaf bits) with
  | none => false
  | some (dLeaf, rows) =>
      let (fs, B) := evalResolved dLeaf .nil 0 rows
      if B <= 0 || !(checkBalanced fs) then false
      else
        let B2 := B * B
        let (fx0, fy0) := getAt 0 fs
        let (fx1, fy1) := getAt 1 fs
        let leftP := PList.cons 0 0 0 (collectAsc (3 + KR) NLAB 0 0 fs)
        let (axEnd, ayEnd) := lastVal 0 0 leftP
        let rightP := PList.cons 0 0 0 (collectAsc 3 (3 + KR) 0 0 fs)
        let qhi' := if qhi < KL then qhi else KL
        checkOrderedPairs B2 (activeRange qlo KL leftP) &&
        checkAllSub B2 (axEnd + fx0) (ayEnd + fy0) (activeRange 0 qhi' leftP) &&
        checkAllAdd B2 fx1 fy1 (activeRange lo KR rightP) &&
        checkOrderedPairs B2 (activeRange 0 hi rightP)


def allInRange (lo hi : Nat) (f : Nat → Bool) : Bool :=
  if hi < lo then true
  else
    let rec go (rem cur : Nat) : Bool :=
      match rem with
      | 0 => true
      | r + 1 => f cur && go r (cur + 1)
    go (hi - lo + 1) lo

def rectsBoundsOk : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | (a, b, c, d) :: rest => a <= b && b <= KR && c <= d && d <= KL && rectsBoundsOk rest

def rectsContains (pv qv : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (a, b, c, d) :: rest => (a <= pv && pv <= b && c <= qv && qv <= d) || rectsContains pv qv rest

def rectsCover (lo hi qlo qhi : Nat) (rects : List (Nat × Nat × Nat × Nat)) : Bool :=
  rectsBoundsOk rects &&
  allInRange lo hi (fun pv =>
    allInRange qlo qhi (fun qv => rectsContains pv qv rects))

structure RefuteGoal where
  assign : List (Nat × Nat)
  lo : Nat
  hi : Nat
  qlo : Nat
  qhi : Nat
  deriving DecidableEq

inductive AgendaStep where
  | cf (bits : Nat)
  | sp (m : Nat)
  | gr (rects : List (Nat × Nat × Nat × Nat))

def runAgenda (nTbl : NormTable) (eTbl : EscapeRowTable) :
    List RefuteGoal → List AgendaStep → Option (List RefuteGoal)
  | ag, [] => some ag
  | g :: rest, .cf bits :: steps =>
      if checkSparseLeaf nTbl eTbl g.assign g.lo g.hi g.qlo g.qhi bits then
        runAgenda nTbl eTbl rest steps
      else none
  | g :: rest, .sp m :: steps =>
      if m < NSPECS then
        runAgenda nTbl eTbl
          (⟨(m, 0) :: g.assign, g.lo, g.hi, g.qlo, g.qhi⟩ ::
           ⟨(m, 1) :: g.assign, g.lo, g.hi, g.qlo, g.qhi⟩ :: rest) steps
      else none
  | g :: rest, .gr rects :: steps =>
      if rectsCover g.lo g.hi g.qlo g.qhi rects then
        runAgenda nTbl eTbl
          (rects.map (fun r => ⟨g.assign, r.1, r.2.1, r.2.2.1, r.2.2.2⟩) ++ rest) steps
      else none
  | [], _ :: _ => none

theorem runAgenda_frame (nTbl : NormTable) (eTbl : EscapeRowTable) :
    ∀ (steps : List AgendaStep) (ag1 ag2 tail : List RefuteGoal),
      runAgenda nTbl eTbl ag1 steps = some ag2 →
      runAgenda nTbl eTbl (ag1 ++ tail) steps = some (ag2 ++ tail) := by
  intro steps
  induction steps with
  | nil =>
      intro ag1 ag2 tail h
      simp only [runAgenda, Option.some.injEq] at h ⊢
      rw [h]
  | cons st rest ih =>
      intro ag1 ag2 tail h
      cases ag1 with
      | nil => simp [runAgenda] at h
      | cons g gs =>
          cases st with
          | cf bits =>
              simp only [List.cons_append, runAgenda] at h ⊢
              split at h
              · rename_i hchk
                simp only [hchk, ↓reduceIte]
                exact ih gs ag2 tail h
              · cases h
          | sp m =>
              simp only [List.cons_append, runAgenda] at h ⊢
              split at h
              · rename_i hm
                simp only [hm, ↓reduceIte]
                exact ih
                  (⟨(m, 0) :: g.assign, g.lo, g.hi, g.qlo, g.qhi⟩ ::
                   ⟨(m, 1) :: g.assign, g.lo, g.hi, g.qlo, g.qhi⟩ :: gs) ag2 tail h
              · cases h
          | gr rects =>
              simp only [List.cons_append, runAgenda, ← List.append_assoc] at h ⊢
              split at h
              · rename_i hcov
                simp only [hcov, ↓reduceIte]
                exact ih
                  (rects.map (fun r => ⟨g.assign, r.1, r.2.1, r.2.2.1, r.2.2.2⟩) ++ gs) ag2 tail h
              · cases h

theorem runAgenda_append_some {nTbl : NormTable} {eTbl : EscapeRowTable}
    {ag1 ag2 ag3 : List RefuteGoal} {s1 s2 : List AgendaStep}
    (h1 : runAgenda nTbl eTbl ag1 s1 = some ag2)
    (h2 : runAgenda nTbl eTbl ag2 s2 = some ag3) :
    runAgenda nTbl eTbl ag1 (s1 ++ s2) = some ag3 := by
  induction s1 generalizing ag1 with
  | nil =>
      simp only [runAgenda, Option.some.injEq] at h1
      subst h1
      exact h2
  | cons st rest ih =>
      cases ag1 with
      | nil => simp [runAgenda] at h1
      | cons g gs =>
          cases st with
          | cf bits =>
              simp only [List.cons_append, runAgenda] at h1 ⊢
              split at h1
              · rename_i hchk
                simp only [hchk, ↓reduceIte]
                exact ih h1
              · cases h1
          | sp m =>
              simp only [List.cons_append, runAgenda] at h1 ⊢
              split at h1
              · rename_i hm
                simp only [hm, ↓reduceIte]
                exact ih h1
              · cases h1
          | gr rects =>
              simp only [List.cons_append, runAgenda] at h1 ⊢
              split at h1
              · rename_i hcov
                simp only [hcov, ↓reduceIte]
                exact ih h1
              · cases h1

theorem runAgenda_cons {nTbl : NormTable} {eTbl : EscapeRowTable}
    {g : RefuteGoal} {rest : List RefuteGoal} {s1 s2 : List AgendaStep}
    (h1 : runAgenda nTbl eTbl [g] s1 = some [])
    (h2 : runAgenda nTbl eTbl rest s2 = some []) :
    runAgenda nTbl eTbl (g :: rest) (s1 ++ s2) = some [] :=
  runAgenda_append_some (runAgenda_frame nTbl eTbl s1 [g] [] rest h1) h2

theorem runAgenda_sp {nTbl : NormTable} {eTbl : EscapeRowTable}
    {assign : List (Nat × Nat)} {lo hi qlo qhi m : Nat} {s0 s1 : List AgendaStep}
    (hm : m < NSPECS)
    (h0 : runAgenda nTbl eTbl [⟨(m, 0) :: assign, lo, hi, qlo, qhi⟩] s0 = some [])
    (h1 : runAgenda nTbl eTbl [⟨(m, 1) :: assign, lo, hi, qlo, qhi⟩] s1 = some []) :
    runAgenda nTbl eTbl [⟨assign, lo, hi, qlo, qhi⟩] (.sp m :: (s0 ++ s1)) = some [] := by
  simp only [runAgenda, hm, ↓reduceIte]
  exact runAgenda_cons h0 h1

theorem runAgenda_gr {nTbl : NormTable} {eTbl : EscapeRowTable}
    {assign : List (Nat × Nat)} {lo hi qlo qhi : Nat}
    {rects : List (Nat × Nat × Nat × Nat)} {s : List AgendaStep}
    (hcov : rectsCover lo hi qlo qhi rects = true)
    (hs : runAgenda nTbl eTbl
      (rects.map (fun r => ⟨assign, r.1, r.2.1, r.2.2.1, r.2.2.2⟩)) s = some []) :
    runAgenda nTbl eTbl [⟨assign, lo, hi, qlo, qhi⟩] (.gr rects :: s) = some [] := by
  simp only [runAgenda, hcov, ↓reduceIte, List.append_nil]
  exact hs

end MoserWorm.Cert
