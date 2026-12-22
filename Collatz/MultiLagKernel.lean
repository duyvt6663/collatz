/-!
# Zero-Mathlib Kernel Evaluators & Tables for `Collatz.MultiLagOrderedCoverage`
-/

namespace Collatz.MultiLagOrderedCoverage

@[inline] def bIf {α : Type} (c : Bool) (t f : α) : α :=
  match c with
  | true => t
  | false => f

@[simp] theorem bIf_true {α : Type} (t f : α) : bIf true t f = t := rfl
@[simp] theorem bIf_false {α : Type} (t f : α) : bIf false t f = f := rfl

@[inline] def natMax (a b : Nat) : Nat :=
  bIf (Nat.ble a b) b a


def reachesMCap (m : Nat) : Nat → Nat → Nat → Nat → Bool
  | x, _rcap, remE, 0 => Nat.beq x m && Nat.beq remE 0
  | x, rcap, remE, fuel + 1 =>
      bIf (Nat.ble (m + 1) x && Nat.ble x rcap)
        (bIf (Nat.beq (x % 2) 0)
          (bIf (Nat.ble 1 remE) (reachesMCap m (x / 2) (rcap / 2) (remE - 1) fuel) false)
          (reachesMCap m ((3 * x - m) / 2) rcap remE fuel))
        (Nat.beq x m && Nat.beq remE 0)


def scanRowNmFast (m Lf3m f cap : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | _, ct, cnm, 0 => (ct, cnm)
  | b, ct, cnm, steps + 1 =>
      bIf (Nat.ble b cap)
        (bIf (reachesMCap m b cap f 30)
          (let uMod3 := ((Lf3m - b) / m) % 3
           let cnm' := bIf (Nat.beq uMod3 2) cnm (cnm + 1)
           scanRowNmFast m Lf3m f cap (b + m) (ct + 1) cnm' steps)
          (scanRowNmFast m Lf3m f cap (b + m) ct cnm steps))
        (ct, cnm)


def scanRowOzFast (m Lf3m f cap : Nat) : Nat → Nat → Nat → Nat
  | _, coz, 0 => coz
  | b, coz, steps + 1 =>
      bIf (Nat.ble b cap)
        (bIf (reachesMCap m b cap f 30)
          (let uMod3 := ((Lf3m - b) / m) % 3
           let coz' := bIf (Nat.beq (b % 2) 1 && Nat.beq uMod3 0) (coz + 1) coz
           scanRowOzFast m Lf3m f cap (b + m) coz' steps)
          (scanRowOzFast m Lf3m f cap (b + m) coz steps))
        coz


def evalRowsNm (t L ec F : Nat) : Nat → Nat × Nat
  | 0 => (0, 2 ^ (F - 1))
  | f + 1 =>
      let prev := evalRowsNm t L ec F f
      let m := 3 ^ t
      let p2 := 2 ^ f
      let Lf := L * p2
      let rem := Lf % m
      let b0 := bIf (Nat.beq rem 0) m (m + rem)
      let cap := m * p2
      let r := scanRowNmFast m (3 * cap + Lf) f cap b0 0 0 (p2 + 1)
      let ct_ec := bIf (Nat.beq f ec) r.1 prev.1
      let w4 := 4 ^ (F - 1 - f)
      (ct_ec, prev.2 + r.2 * w4)


def evalRowsOz (td L F : Nat) : Nat → Nat
  | 0 => 2 ^ (F - 1)
  | f + 1 =>
      let prev := evalRowsOz td L F f
      let m := 3 ^ td
      let p2 := 2 ^ f
      let Lf := L * p2
      let rem := Lf % m
      let b0 := bIf (Nat.beq rem 0) m (m + rem)
      let cap := m * p2
      let coz := scanRowOzFast m (3 * cap + Lf) f cap b0 0 (p2 + 1)
      let w4 := 4 ^ (F - 1 - f)
      prev + coz * w4


def checkNmTuple (t L ec F : Nat) : Bool :=
  Nat.ble 1 t && Nat.ble 1 ec && Nat.ble (ec + 1) F && Nat.ble F 12 &&
  let ev := evalRowsNm t L ec F F
  let mult := 2 ^ (30 - 2 * F)
  let den := ((2 ^ (14 - ec)) - 1) ^ 2
  Nat.beq ev.1 1 &&
  Nat.ble (31 * mult * ev.2 + 1) (100 * den) &&
  Nat.ble (mult * ev.2 + 1) (199 * den)


def checkOzTuple (td L ec F : Nat) : Bool :=
  Nat.ble 1 ec && Nat.ble (ec + 1) F && Nat.ble F 12 &&
  let soz := evalRowsOz td L F F
  let mult := 2 ^ (30 - 2 * F)
  let den := (3 * (2 ^ (13 - ec)) - 1) ^ 2
  Nat.ble (48 * mult * soz + 1) (1000 * den)


@[inline] def sel3 {α : Type} (c0 c1 c2 : α) (idx : Nat) : α :=
  bIf (Nat.ble 2 idx) c2 (bIf (Nat.ble 1 idx) c1 c0)


@[inline] def sel9 {α : Type} (c0 c1 c2 c3 c4 c5 c6 c7 c8 : α) (idx : Nat) : α :=
  bIf (Nat.ble 5 idx)
    (bIf (Nat.ble 7 idx) (bIf (Nat.ble 8 idx) c8 c7) (bIf (Nat.ble 6 idx) c6 c5))
    (bIf (Nat.ble 2 idx)
      (bIf (Nat.ble 4 idx) c4 (bIf (Nat.ble 3 idx) c3 c2))
      (bIf (Nat.ble 1 idx) c1 c0))


inductive MTree where
  | val (w : Nat)
  | n3 (c0 c1 c2 : MTree)
  | n9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : MTree)


def mtree1 : MTree := .val 0x3ffffffffffcff

def mtree2 : MTree := .val 0x37fffff3c7df7f

def mtree3 : MTree := .n3 (.val 0x37ff3fffcfdfff) (.val 0x3fffecf1ff7f71) (.val 0x3fc7fffff7fdff)

def mtree4 : MTree := .n9 (.val 0x3fff3ffffffcff) (.val 0x37ffefffff7f7f) (.val 0x3fcfffffffffff) (.val 0x37cfffffc7dff3) (.val 0x3ffffff3cffdfd) (.val 0x3fff3ff5f7fff3) (.val 0x3ffffff3ff3f7f) (.val 0x3fcf3cfdfffff3) (.val 0x37f7ffffcf7d7f)

def mtree5 : MTree := .n9 (.n3 (.val 0x3fcfffffffffff) (.val 0x3fcfeff7ff7fff) (.val 0x3fffffffffffff)) (.n3 (.val 0x3fcfffffcfff7f) (.val 0x3fcffcffffff7d) (.val 0x3fcf3cf7ffffff)) (.n3 (.val 0x3fff3fffffff7f) (.val 0x3fcf3cffffff7f) (.val 0x3fffffffffff7f)) (.n3 (.val 0x3fff3ffffffff3) (.val 0x3fffffffffff73) (.val 0x3fcffdfff7ffff)) (.n3 (.val 0x3ffffff3f7dff3) (.val 0x3ffffff1fffff3) (.val 0x37fffffdf7fff3)) (.n3 (.val 0x37ffffffffffff) (.val 0x3ffffff1cffcf3) (.val 0x37ffffffffffff)) (.n3 (.val 0x37fffff3cffcff) (.val 0x37ffffffcffdff) (.val 0x3ffffff3cffdff)) (.n3 (.val 0x37ffffffffffff) (.val 0x3fffffffcffdff) (.val 0x3fffffffcffdff)) (.n3 (.val 0x3fcffff3cf3ff7) (.val 0x3fffffffff7fff) (.val 0x3fc7fff7cf7dff))

def mtree6 : MTree := .n9 (.n9 (.val 0x3fcfffffffffff) (.val 0x3fffffffff7f7f) (.val 0x3ffffffffffdff) (.val 0x3fcfffffffffff) (.val 0x3ffffcf3cfff7f) (.val 0x3fff3fffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffcf3ffff7f) (.val 0x3fcffff7fffdff)) (.n9 (.val 0x3fffffffcffff3) (.val 0x3ffffff3ffff7f) (.val 0x3fffffffffffff) (.val 0x3fffffffc7fff3) (.val 0x3ffffffdffffff) (.val 0x3fcffff7ffffff) (.val 0x3fdfffffcfff7f) (.val 0x3ffffff1fffcff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fffffffcfffff) (.val 0x37fffff7fffdff) (.val 0x3fffffffffffff) (.val 0x3ffffff3cfffff) (.val 0x3ffffff7fffdff) (.val 0x3ffffffff7ffff) (.val 0x37ffffffcffff7) (.val 0x3fffffffffffff) (.val 0x3fffffffff7fff)) (.n9 (.val 0x3ffffff3fffcff) (.val 0x3fcffff7ffffff) (.val 0x3fffffffffffff) (.val 0x37ffffffcfffff) (.val 0x3fcffffffffffd) (.val 0x3ffffcffffffff) (.val 0x3fcf3fffffffff) (.val 0x3fcffffffffff3) (.val 0x3fffffffcfff7f)) (.n9 (.val 0x3fff3fffffffff) (.val 0x3fffffffff7ff3) (.val 0x3ffffdffffffff) (.val 0x3fcfffffffdfff) (.val 0x3ffffff3cfff73) (.val 0x37fffffdffffff) (.val 0x3fffffffffffff) (.val 0x3ffffcffcffff3) (.val 0x37cffff3fffdff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffcfff7f) (.val 0x3fcffff3fffdff) (.val 0x3ffffffffffff3) (.val 0x3fffffffcfffff) (.val 0x3fcffff7fffdff) (.val 0x3fffffffff3fff) (.val 0x3ffffffdffffff) (.val 0x3fc7fff7fffdff)) (.n9 (.val 0x3fffffffcfffff) (.val 0x3fffefffffffff) (.val 0x3fcfffffffffff) (.val 0x3ffffff3ffff7f) (.val 0x3ffffffffffdff) (.val 0x3fcffff7ffffff) (.val 0x3ffffff3cfff7f) (.val 0x3fff3fffffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fcffffff7ffff) (.val 0x37fffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3ffffffff7fff3) (.val 0x37fffff3fffcff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x37ff3ff3fffcff) (.val 0x3ffffffffffff3) (.val 0x3fffffffcfffff) (.val 0x37cfffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fcffff3fffdff) (.val 0x3ffffff3cf7ff3) (.val 0x37ffffffcfffff))

def mtree7_0 : MTree := .n9 (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffffffffdff) (.val 0x3fcfffffcfffff) (.val 0x3fffffffffffff) (.val 0x3fff3ff7ffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffcffffff73) (.val 0x3fcfffffffffff)) (.n9 (.val 0x3ffffffffffff3) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffc7ffff) (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffffffffcf3) (.val 0x37ffffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x37fffff7ffffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x37fffff3ffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffff7ffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x3fff3fffffff7f) (.val 0x3ffffff3ffffff) (.val 0x3fffffffcfff7f)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffff7ff3) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffcfff7f) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffffffffdff)) (.n9 (.val 0x3ffffff3cfffff) (.val 0x3fffffffffffff) (.val 0x3ffffff3ffffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffff3fff) (.val 0x3ffffffdffffff) (.val 0x3ffffffffffdff)) (.n9 (.val 0x3fffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3fcffff3ffffff) (.val 0x3ffffff3fffdff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x3fff3cffffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x37fffff3cfffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffffff7ffff) (.val 0x3fffffffffffff) (.val 0x3ffffffffffff3) (.val 0x3fffffffffffff)) (.n9 (.val 0x3ffffffffffcff) (.val 0x3ffffff7ffffff) (.val 0x3fcfffffffffff) (.val 0x37ffffffcfffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffcfffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffff7ff3) (.val 0x37ffffffffffff))

def mtree7_1 : MTree := .n9 (.n9 (.val 0x3fffffffffffff) (.val 0x3ffffff7ffff7f) (.val 0x3fcfffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffffff73) (.val 0x3fcfffffffffff) (.val 0x3ffffffffffff3) (.val 0x3ffffff5cfffff) (.val 0x3fffffffffffff) (.val 0x3fdfffffcfff7f) (.val 0x3fffffffffffff) (.val 0x3ffffffffffdff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3ffffffffffdff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3ffffff7cfffff) (.val 0x3fffffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3fffffffff7dff)) (.n9 (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fcffff3ffffff) (.val 0x3ffffffffffffd) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fff3fffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffdffffffff) (.val 0x37cffff3cfffff) (.val 0x3ffffff3fffff3) (.val 0x37fffffdf7ffff) (.val 0x3fffffffffffff) (.val 0x3ffffcffcfffff) (.val 0x3fcfffffffffff)) (.n9 (.val 0x3ffffffffffcff) (.val 0x3ffffff3ffffff) (.val 0x3ffffffffffdff) (.val 0x37ffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3fcffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fc7ffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffeff7ffff7f) (.val 0x3fffffffffffff) (.val 0x3fffffffcfff7f) (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffffff7f) (.val 0x3fffffffffffff) (.val 0x3ffffffffffff3) (.val 0x3fffffffffffff) (.val 0x3ffffffffffff3) (.val 0x37fffff3ffffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3ffffffffffff3) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3ffffff3cfffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffcffdff))

def mtree7_2 : MTree := .n9 (.n9 (.val 0x3fcfffffffffff) (.val 0x3fffffffff7fff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3ffffcffcfff7f) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fcffff3ffffff) (.val 0x3ffffffffffdff)) (.n9 (.val 0x3fff3fffcfffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffff1cfffff) (.val 0x3fcfffffffffff)) (.n9 (.val 0x3fffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3ffffffffffdff) (.val 0x37fffff3ffffff) (.val 0x3ffffffffffdff) (.val 0x3ffffff7f7ffff) (.val 0x3ffffffffffff7) (.val 0x3fffffffffffff) (.val 0x3fcfffffffffff)) (.n9 (.val 0x3ffffffffffcff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x37ffffffffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffcf7ffffff) (.val 0x3fcffff3ffffff) (.val 0x3ffffffffffff3) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffffff7f) (.val 0x3fcfffffffffff) (.val 0x3fffffffffdfff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x37fffff3ffffff) (.val 0x3ffffffffffff3) (.val 0x37fffff3ffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffcfff7f) (.val 0x3fcfffffffffff) (.val 0x3ffffffffffff3) (.val 0x3ffffff7ffffff) (.val 0x3ffffffffffdff) (.val 0x3fffffffffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffff7cfffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffff7fff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffff7f) (.val 0x3fffffffffffff) (.val 0x3fffffffcfff7f) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3ffffff3cfffff) (.val 0x3fffffffffffff) (.val 0x3fcffffff7ffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffffffffcff) (.val 0x3fcffffdffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x37ff3ff3cfffff) (.val 0x3fffffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fcfffffffffff) (.val 0x3ffffffffffdff) (.val 0x3fffffffffffff) (.val 0x3ffffffffffdff) (.val 0x3fffffffcfffff) (.val 0x3fcfffffffffff))


def lookupM81 (tr : MTree) (z : Nat) : Nat :=
  match tr with
  | .n9 c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      let t1 := sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 (z / 243)
      let r1 := z % 243
      match t1 with
      | .n9 d0 d1 d2 d3 d4 d5 d6 d7 d8 =>
          match sel9 d0 d1 d2 d3 d4 d5 d6 d7 d8 (r1 / 27) with
          | .val w => (w / (4 ^ (r1 % 27))) % 4
          | _ => 3
      | _ => 3
  | _ => 3


def minHTable (t zMod : Nat) : Nat :=
  bIf (Nat.ble 5 t)
    (bIf (Nat.ble 6 t)
      (bIf (Nat.ble 7 t)
        (bIf (Nat.beq t 7)
          (bIf (Nat.ble 6561 zMod) 3
            (lookupM81 (sel3 mtree7_0 mtree7_1 mtree7_2 (zMod / 2187)) (zMod % 2187)))
          3)
        (bIf (Nat.ble 2187 zMod) 3 (lookupM81 mtree6 zMod)))
      (bIf (Nat.ble 729 zMod) 3
        (match mtree5 with
         | .n9 c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
             let t1 := sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 (zMod / 81)
             let r1 := zMod % 81
             match t1 with
             | .n3 d0 d1 d2 =>
                 match sel3 d0 d1 d2 (r1 / 27) with
                 | .val w => (w / (4 ^ (r1 % 27))) % 4
                 | _ => 3
             | _ => 3
         | _ => 3)))
    (bIf (Nat.ble 2 t)
      (bIf (Nat.ble 3 t)
        (bIf (Nat.ble 4 t)
          (bIf (Nat.beq t 4)
            (bIf (Nat.ble 243 zMod) 3
              (match mtree4 with
               | .n9 c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
                   match sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 (zMod / 27) with
                   | .val w => (w / (4 ^ (zMod % 27))) % 4
                   | _ => 3
               | _ => 3))
            3)
          (bIf (Nat.ble 81 zMod) 3
            (match mtree3 with
             | .n3 d0 d1 d2 =>
                 match sel3 d0 d1 d2 (zMod / 27) with
                 | .val w => (w / (4 ^ (zMod % 27))) % 4
                 | _ => 3
             | _ => 3)))
        (bIf (Nat.ble 27 zMod) 3
          (match mtree2 with | .val w => (w / (4 ^ zMod)) % 4 | _ => 3)))
      (bIf (Nat.beq t 1)
        (bIf (Nat.ble 9 zMod) 3
          (match mtree1 with | .val w => (w / (4 ^ zMod)) % 4 | _ => 3))
        3))


def isCertifiedPassKey (h t zMod : Nat) : Bool :=
  Nat.ble h 2 && Nat.ble 1 t && Nat.ble t 7 &&
  Nat.ble (zMod + 1) (3 ^ (t + 1)) && Nat.ble (minHTable t zMod) h


def split3Cap (n : Nat) : Nat → Nat × Nat
  | 0 => (0, n)
  | rem + 1 =>
      bIf (Nat.beq (n % 3) 0)
        (let p := split3Cap (n / 3) rem; (p.1 + 1, p.2))
        (0, n)


inductive CertBST where
  | nil
  | node (idx a b c d : Nat) (l r : CertBST)


def lookupCertBST (k : Nat) : CertBST → Option (Nat × Nat × Nat × Nat)
  | .nil => none
  | .node idx a b c d l r =>
      bIf (Nat.beq k idx) (some (a, b, c, d))
        (bIf (Nat.ble (k + 1) idx) (lookupCertBST k l) (lookupCertBST k r))


def checkAllCertBST (f : Nat → Nat → Nat → Nat → Bool) : CertBST → Bool
  | .nil => true
  | .node _ a b c d l r => f a b c d && checkAllCertBST f l && checkAllCertBST f r


inductive WitBST where
  | nil
  | node (key v lastNm lastOz : Nat) (steps : List (Nat × Nat × Nat)) (l r : WitBST)


def lookupWitBST (k : Nat) : WitBST → Option (Nat × Nat × Nat × List (Nat × Nat × Nat))
  | .nil => none
  | .node key v lastNm lastOz steps l r =>
      bIf (Nat.beq k key) (some (v, lastNm, lastOz, steps))
        (bIf (Nat.ble (k + 1) key) (lookupWitBST k l) (lookupWitBST k r))


def appendUnitSteps (nmIdx ozIdx : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | k + 1 => (1, nmIdx, ozIdx) :: appendUnitSteps nmIdx ozIdx k


def checkWitnessStep (nmTree ozTree : CertBST) (j' x' ec' nmIdx ozIdx : Nat) : Bool :=
  bIf (Nat.beq ec' 0) true
    (let hs := split3Cap (x' + 1) 12
     let hj := hs.1
     let sj := hs.2
     Nat.ble 1 (sj % 3) && Nat.ble (hj + 1) j' &&
     let tj := j' - hj
     let zj1 := sj * (2 ^ hj)
     let lv := (zj1 * (2 ^ tj)) % (3 ^ (tj + 1))
     let ld := (zj1 * (2 ^ (tj - 1))) % (3 ^ tj)
     match lookupCertBST nmIdx nmTree, lookupCertBST ozIdx ozTree with
     | some (tn, ln, ecn, _Fn), some (toz, loz, ecoz, _Foz) =>
         Nat.beq tn tj && Nat.beq ln lv && Nat.beq ecn ec' &&
         Nat.beq toz (tj - 1) && Nat.beq loz ld && Nat.beq ecoz ec'
     | _, _ => false)


def checkWitnessLoop (nmTree ozTree : CertBST) :
    Nat → Nat → Nat → List (Nat × Nat × Nat) → Option (Nat × Nat)
  | j, x, _ec, [] => some (j, x)
  | j, x, ec, (q0, nmIdx, ozIdx) :: rest =>
      bIf (Nat.ble 1 q0)
        (let n3 := 3 * x + 1
         let p2 := 2 ^ q0
         let x' := n3 / p2
         bIf (Nat.beq (n3 % p2) 0 && Nat.beq (x' % 2) 1)
           (let j' := j + 1
            let ec' := ec + (q0 - 1)
            bIf (checkWitnessStep nmTree ozTree j' x' ec' nmIdx ozIdx)
              (checkWitnessLoop nmTree ozTree j' x' ec' rest) none)
           none)
        none


def checkOnePassKey (nmTree ozTree : CertBST) (witTree : WitBST) (h t zMod : Nat) : Bool :=
  bIf (isCertifiedPassKey h t zMod)
    (match lookupWitBST (t * 8192 + zMod) witTree with
     | none => false
     | some (v, lastNm, lastOz, baseSteps) =>
         Nat.ble 16384 v && Nat.beq (v % 2) 1 && Nat.beq (v % 3) 2 &&
         let fullSteps := baseSteps ++ appendUnitSteps lastNm lastOz (h - minHTable t zMod)
         match checkWitnessLoop nmTree ozTree 0 v 0 fullSteps with
         | none => false
         | some (len, y) =>
             let hs := split3Cap (y + 1) 12
             Nat.ble 1 (hs.2 % 3) && Nat.beq hs.1 h && Nat.beq len (h + t) &&
             Nat.beq ((hs.2 * (2 ^ hs.1) - 1) % (3 ^ (t + 1))) zMod)
    true


def checkRange (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && checkRange f n


def countRange (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bIf (f n) 1 0 + countRange f n


def countPassTriples (maxT : Nat) : Nat :=
  (List.range 3).foldl (fun acc h =>
    (List.range maxT).foldl (fun acc2 t0 =>
      let t := t0 + 1
      acc2 + countRange (fun z => isCertifiedPassKey h t z) (3 ^ (t + 1))) acc) 0


def countPassBaseKeys (maxT : Nat) : Nat :=
  (List.range maxT).foldl (fun acc t0 =>
    let t := t0 + 1
    acc + countRange (fun z => Nat.ble (minHTable t z) 2) (3 ^ (t + 1))) 0


def checkAllPassKeys (nmTree ozTree : CertBST) (witTree : WitBST) : Bool :=
  checkRange (fun h =>
    checkRange (fun t =>
      bIf (Nat.ble 1 t)
        (checkRange (fun zMod => checkOnePassKey nmTree ozTree witTree h t zMod) (3 ^ (t + 1)))
        true) 8) 3


def nmSub0 : CertBST := .node 61 5 14 5 10 (.node 30 4 43 5 10 (.node 14 3 44 5 10 (.node 6 2 23 3 6 (.node 2 2 2 1 2 (.node 0 1 1 1 2 (.nil) (.node 1 2 1 5 10 (.nil) (.nil))) (.node 4 2 16 3 6 (.node 3 2 13 4 8 (.nil) (.nil)) (.node 5 2 17 2 4 (.nil) (.nil)))) (.node 10 3 26 4 8 (.node 8 3 5 3 6 (.node 7 3 4 1 2 (.nil) (.nil)) (.node 9 3 7 2 4 (.nil) (.nil))) (.node 12 3 37 4 8 (.node 11 3 28 4 8 (.nil) (.nil)) (.node 13 3 41 5 10 (.nil) (.nil))))) (.node 22 3 79 4 8 (.node 18 3 62 5 10 (.node 16 3 49 2 4 (.node 15 3 46 3 6 (.nil) (.nil)) (.node 17 3 56 5 10 (.nil) (.nil))) (.node 20 3 70 3 6 (.node 19 3 67 3 6 (.nil) (.nil)) (.node 21 3 77 4 8 (.nil) (.nil)))) (.node 26 4 10 3 6 (.node 24 4 7 5 10 (.node 23 4 5 5 10 (.nil) (.nil)) (.node 25 4 8 1 2 (.nil) (.nil))) (.node 28 4 14 2 4 (.node 27 4 11 3 6 (.nil) (.nil)) (.node 29 4 17 2 4 (.nil) (.nil)))))) (.node 45 4 143 2 4 (.node 37 4 107 4 8 (.node 33 4 73 4 8 (.node 31 4 47 5 10 (.nil) (.node 32 4 50 5 10 (.nil) (.nil))) (.node 35 4 77 4 8 (.node 34 4 74 4 8 (.nil) (.nil)) (.node 36 4 80 4 8 (.nil) (.nil)))) (.node 41 4 133 4 8 (.node 39 4 118 5 10 (.node 38 4 113 4 8 (.nil) (.nil)) (.node 40 4 119 5 10 (.nil) (.nil))) (.node 43 4 137 4 8 (.node 42 4 134 3 6 (.nil) (.nil)) (.node 44 4 140 3 6 (.nil) (.nil))))) (.node 53 4 206 3 6 (.node 49 4 185 5 10 (.node 47 4 181 5 10 (.node 46 4 163 5 10 (.nil) (.nil)) (.node 48 4 182 5 10 (.nil) (.nil))) (.node 51 4 197 3 6 (.node 50 4 193 5 10 (.nil) (.nil)) (.node 52 4 203 3 6 (.nil) (.nil)))) (.node 57 4 233 4 8 (.node 55 4 227 4 8 (.node 54 4 226 4 8 (.nil) (.nil)) (.node 56 4 230 4 8 (.nil) (.nil))) (.node 59 5 1 5 10 (.node 58 4 241 5 10 (.nil) (.nil)) (.node 60 5 7 5 10 (.nil) (.nil))))))) (.node 92 5 355 5 10 (.node 76 5 136 5 11 (.node 68 5 31 4 8 (.node 64 5 22 3 6 (.node 62 5 16 1 2 (.nil) (.node 63 5 20 3 6 (.nil) (.nil))) (.node 66 5 25 3 6 (.node 65 5 23 4 8 (.nil) (.nil)) (.node 67 5 28 2 4 (.nil) (.nil)))) (.node 72 5 119 5 10 (.node 70 5 37 3 6 (.node 69 5 34 2 4 (.nil) (.nil)) (.node 71 5 43 2 4 (.nil) (.nil))) (.node 74 5 127 5 10 (.node 73 5 121 5 10 (.nil) (.nil)) (.node 75 5 133 5 10 (.nil) (.nil))))) (.node 84 5 232 4 8 (.node 80 5 214 4 8 (.node 78 5 209 4 8 (.node 77 5 142 5 10 (.nil) (.nil)) (.node 79 5 211 4 8 (.nil) (.nil))) (.node 82 5 223 4 8 (.node 81 5 217 4 8 (.nil) (.nil)) (.node 83 5 226 4 8 (.nil) (.nil)))) (.node 88 5 344 5 10 (.node 86 5 325 4 8 (.node 85 5 313 4 8 (.nil) (.nil)) (.node 87 5 331 4 8 (.nil) (.nil))) (.node 90 5 347 5 10 (.node 89 5 346 5 10 (.nil) (.nil)) (.node 91 5 349 5 10 (.nil) (.nil)))))) (.node 107 5 490 5 10 (.node 99 5 397 4 8 (.node 95 5 388 5 10 (.node 93 5 361 5 10 (.nil) (.node 94 5 386 5 10 (.nil) (.nil))) (.node 97 5 391 4 8 (.node 96 5 389 4 8 (.nil) (.nil)) (.node 98 5 394 3 6 (.nil) (.nil)))) (.node 103 5 421 2 4 (.node 101 5 406 3 6 (.node 100 5 403 4 8 (.nil) (.nil)) (.node 102 5 412 3 6 (.nil) (.nil))) (.node 105 5 481 5 10 (.node 104 5 479 5 10 (.nil) (.nil)) (.node 106 5 482 5 10 (.nil) (.nil))))) (.node 115 5 569 5 10 (.node 111 5 538 5 10 (.node 109 5 533 5 10 (.node 108 5 496 5 10 (.nil) (.nil)) (.node 110 5 535 5 10 (.nil) (.nil))) (.node 113 5 547 5 10 (.node 112 5 541 5 11 (.nil) (.nil)) (.node 114 5 550 5 10 (.nil) (.nil)))) (.node 119 5 583 3 6 (.node 117 5 572 5 10 (.node 116 5 571 5 10 (.nil) (.nil)) (.node 118 5 580 5 10 (.nil) (.nil))) (.node 121 5 595 3 6 (.node 120 5 586 5 10 (.nil) (.nil)) (.node 122 5 601 3 6 (.nil) (.nil)))))))

def nmSub1 : CertBST := .node 185 6 1022 5 10 (.node 154 6 95 3 6 (.node 138 6 43 5 10 (.node 130 5 691 4 8 (.node 126 5 673 4 8 (.node 124 5 668 4 8 (.nil) (.node 125 5 670 4 8 (.nil) (.nil))) (.node 128 5 682 4 8 (.node 127 5 676 4 8 (.nil) (.nil)) (.node 129 5 685 4 8 (.nil) (.nil)))) (.node 134 6 5 5 10 (.node 132 5 715 5 10 (.node 131 5 713 5 10 (.nil) (.nil)) (.node 133 5 721 5 10 (.nil) (.nil))) (.node 136 6 32 1 2 (.node 135 6 28 5 10 (.nil) (.nil)) (.node 137 6 40 3 6 (.nil) (.nil))))) (.node 146 6 59 3 6 (.node 142 6 49 4 8 (.node 140 6 46 4 8 (.node 139 6 44 3 6 (.nil) (.nil)) (.node 141 6 47 5 10 (.nil) (.nil))) (.node 144 6 53 4 8 (.node 143 6 50 3 6 (.nil) (.nil)) (.node 145 6 56 2 4 (.nil) (.nil)))) (.node 150 6 74 3 6 (.node 148 6 65 4 8 (.node 147 6 62 4 8 (.nil) (.nil)) (.node 149 6 68 2 4 (.nil) (.nil))) (.node 152 6 83 3 6 (.node 151 6 77 4 8 (.nil) (.nil)) (.node 153 6 86 2 4 (.nil) (.nil)))))) (.node 169 6 623 4 8 (.node 161 6 371 5 10 (.node 157 6 341 5 10 (.node 155 6 113 2 4 (.nil) (.node 156 6 337 5 10 (.nil) (.nil))) (.node 159 6 353 5 10 (.node 158 6 347 5 10 (.nil) (.nil)) (.node 160 6 365 5 10 (.nil) (.nil)))) (.node 165 6 410 5 10 (.node 163 6 383 5 10 (.node 162 6 380 5 10 (.nil) (.nil)) (.node 164 6 392 5 10 (.nil) (.nil))) (.node 167 6 611 4 8 (.node 166 6 607 4 8 (.nil) (.nil)) (.node 168 6 617 4 8 (.nil) (.nil))))) (.node 177 6 923 4 8 (.node 173 6 650 4 8 (.node 171 6 635 4 8 (.node 170 6 626 4 8 (.nil) (.nil)) (.node 172 6 641 4 8 (.nil) (.nil))) (.node 175 6 662 4 8 (.node 174 6 653 4 8 (.nil) (.nil)) (.node 176 6 680 4 8 (.nil) (.nil)))) (.node 181 6 1012 5 10 (.node 179 6 959 4 8 (.node 178 6 947 4 8 (.nil) (.nil)) (.node 180 6 977 4 8 (.nil) (.nil))) (.node 183 6 1018 5 10 (.node 182 6 1016 5 10 (.nil) (.nil)) (.node 184 6 1021 5 10 (.nil) (.nil))))))) (.node 216 6 1427 5 10 (.node 200 6 1157 4 8 (.node 192 6 1055 5 10 (.node 188 6 1034 5 10 (.node 186 6 1025 5 10 (.nil) (.node 187 6 1031 5 10 (.nil) (.nil))) (.node 190 6 1046 5 10 (.node 189 6 1037 5 10 (.nil) (.nil)) (.node 191 6 1049 5 10 (.nil) (.nil)))) (.node 196 6 1144 5 10 (.node 194 6 1138 5 10 (.node 193 6 1067 5 10 (.nil) (.nil)) (.node 195 6 1142 5 10 (.nil) (.nil))) (.node 198 6 1148 5 10 (.node 197 6 1147 4 8 (.nil) (.nil)) (.node 199 6 1151 4 8 (.nil) (.nil))))) (.node 208 6 1193 4 8 (.node 204 6 1172 5 10 (.node 202 6 1163 4 8 (.node 201 6 1160 5 10 (.nil) (.nil)) (.node 203 6 1166 3 6 (.nil) (.nil))) (.node 206 6 1181 4 8 (.node 205 6 1175 4 8 (.nil) (.nil)) (.node 207 6 1190 3 6 (.nil) (.nil)))) (.node 212 6 1417 5 10 (.node 210 6 1220 3 6 (.node 209 6 1202 3 6 (.nil) (.nil)) (.node 211 6 1247 2 4 (.nil) (.nil))) (.node 214 6 1423 5 10 (.node 213 6 1421 5 10 (.nil) (.nil)) (.node 215 6 1426 5 10 (.nil) (.nil)))))) (.node 232 6 1625 5 10 (.node 224 6 1579 5 10 (.node 220 6 1451 5 10 (.node 218 6 1439 5 10 (.node 217 6 1430 5 10 (.nil) (.nil)) (.node 219 6 1442 5 10 (.nil) (.nil))) (.node 222 6 1460 5 10 (.node 221 6 1454 5 10 (.nil) (.nil)) (.node 223 6 1472 5 10 (.nil) (.nil)))) (.node 228 6 1598 5 10 (.node 226 6 1589 5 10 (.node 225 6 1583 5 10 (.nil) (.nil)) (.node 227 6 1595 5 10 (.nil) (.nil))) (.node 230 6 1613 5 10 (.node 229 6 1607 5 11 (.nil) (.nil)) (.node 231 6 1622 5 10 (.nil) (.nil))))) (.node 240 6 1709 5 10 (.node 236 6 1693 5 10 (.node 234 6 1687 5 10 (.node 233 6 1634 5 10 (.nil) (.nil)) (.node 235 6 1691 5 10 (.nil) (.nil))) (.node 238 6 1697 5 10 (.node 237 6 1696 5 10 (.nil) (.nil)) (.node 239 6 1700 5 10 (.nil) (.nil)))) (.node 244 6 1730 5 10 (.node 242 6 1721 5 10 (.node 241 6 1712 5 10 (.nil) (.nil)) (.node 243 6 1724 5 10 (.nil) (.nil))) (.node 246 6 1742 5 10 (.node 245 6 1733 3 6 (.nil) (.nil)) (.node 247 6 1757 3 6 (.nil) (.nil)))))))

def nmSub2 : CertBST := .node 310 7 979 5 10 (.node 279 7 98 4 8 (.node 263 6 2123 5 10 (.node 255 6 2003 4 8 (.node 251 6 1984 4 8 (.node 249 6 1787 3 6 (.nil) (.node 250 6 1814 3 6 (.nil) (.nil))) (.node 253 6 1994 4 8 (.node 252 6 1988 4 8 (.nil) (.nil)) (.node 254 6 2000 4 8 (.nil) (.nil)))) (.node 259 6 2030 4 8 (.node 257 6 2018 4 8 (.node 256 6 2012 4 8 (.nil) (.nil)) (.node 258 6 2027 4 8 (.nil) (.nil))) (.node 261 6 2057 4 8 (.node 260 6 2039 4 8 (.nil) (.nil)) (.node 262 6 2119 5 10 (.nil) (.nil))))) (.node 271 7 64 1 2 (.node 267 6 2153 5 10 (.node 265 6 2135 5 10 (.node 264 6 2129 5 10 (.nil) (.nil)) (.node 266 6 2147 5 10 (.nil) (.nil))) (.node 269 6 2174 5 10 (.node 268 6 2162 5 10 (.nil) (.nil)) (.node 270 7 56 5 10 (.nil) (.nil)))) (.node 275 7 89 5 10 (.node 273 7 86 5 10 (.node 272 7 80 3 6 (.nil) (.nil)) (.node 274 7 88 3 6 (.nil) (.nil))) (.node 277 7 94 5 10 (.node 276 7 92 4 8 (.nil) (.nil)) (.node 278 7 97 5 10 (.nil) (.nil)))))) (.node 294 7 145 3 6 (.node 286 7 115 4 8 (.node 282 7 106 4 8 (.node 280 7 100 3 6 (.nil) (.node 281 7 101 5 10 (.nil) (.nil))) (.node 284 7 109 5 10 (.node 283 7 107 4 8 (.nil) (.nil)) (.node 285 7 112 2 4 (.nil) (.nil)))) (.node 290 7 130 4 8 (.node 288 7 124 4 8 (.node 287 7 118 3 6 (.nil) (.nil)) (.node 289 7 127 4 8 (.nil) (.nil))) (.node 292 7 136 2 4 (.node 291 7 133 5 10 (.nil) (.nil)) (.node 293 7 139 4 8 (.nil) (.nil))))) (.node 302 7 190 3 6 (.node 298 7 163 4 8 (.node 296 7 154 4 8 (.node 295 7 148 3 6 (.nil) (.nil)) (.node 297 7 157 5 10 (.nil) (.nil))) (.node 300 7 172 2 4 (.node 299 7 166 3 6 (.nil) (.nil)) (.node 301 7 175 4 8 (.nil) (.nil)))) (.node 306 7 226 2 4 (.node 304 7 199 4 8 (.node 303 7 193 3 6 (.nil) (.nil)) (.node 305 7 217 3 6 (.nil) (.nil))) (.node 308 7 307 2 4 (.node 307 7 253 3 6 (.nil) (.nil)) (.node 309 7 971 5 10 (.nil) (.nil))))))) (.node 341 7 2785 4 8 (.node 325 7 1789 4 8 (.node 317 7 1063 5 10 (.node 313 7 1009 5 10 (.node 311 7 991 5 10 (.nil) (.node 312 7 1003 5 10 (.nil) (.nil))) (.node 315 7 1039 5 10 (.node 314 7 1027 5 10 (.nil) (.nil)) (.node 316 7 1057 5 10 (.nil) (.nil)))) (.node 321 7 1117 5 10 (.node 319 7 1084 5 10 (.node 318 7 1081 5 10 (.nil) (.nil)) (.node 320 7 1108 5 10 (.nil) (.nil))) (.node 323 7 1198 5 10 (.node 322 7 1144 5 10 (.nil) (.nil)) (.node 324 7 1781 4 8 (.nil) (.nil))))) (.node 333 7 1873 4 8 (.node 329 7 1837 4 8 (.node 327 7 1813 4 8 (.node 326 7 1801 4 8 (.nil) (.nil)) (.node 328 7 1819 4 8 (.nil) (.nil))) (.node 331 7 1849 4 8 (.node 330 7 1846 4 8 (.nil) (.nil)) (.node 332 7 1867 4 8 (.nil) (.nil)))) (.node 337 7 1927 4 8 (.node 335 7 1894 4 8 (.node 334 7 1891 4 8 (.nil) (.nil)) (.node 336 7 1918 4 8 (.nil) (.nil))) (.node 339 7 2008 4 8 (.node 338 7 1954 4 8 (.nil) (.nil)) (.node 340 7 2737 4 8 (.nil) (.nil)))))) (.node 356 7 3046 5 10 (.node 348 7 3014 5 10 (.node 344 7 2899 4 8 (.node 342 7 2809 4 8 (.nil) (.node 343 7 2845 4 8 (.nil) (.nil))) (.node 346 7 3004 5 10 (.node 345 7 2996 5 10 (.nil) (.nil)) (.node 347 7 3008 5 10 (.nil) (.nil)))) (.node 352 7 3031 5 10 (.node 350 7 3022 5 10 (.node 349 7 3016 5 10 (.nil) (.nil)) (.node 351 7 3023 5 10 (.nil) (.nil))) (.node 354 7 3040 5 10 (.node 353 7 3034 5 10 (.nil) (.nil)) (.node 355 7 3043 5 10 (.nil) (.nil))))) (.node 364 7 3106 5 10 (.node 360 7 3070 5 10 (.node 358 7 3061 5 10 (.node 357 7 3055 5 10 (.nil) (.nil)) (.node 359 7 3064 5 10 (.nil) (.nil))) (.node 362 7 3082 5 10 (.node 361 7 3079 5 10 (.nil) (.nil)) (.node 363 7 3091 5 10 (.nil) (.nil)))) (.node 368 7 3169 5 10 (.node 366 7 3115 5 10 (.node 365 7 3109 5 10 (.nil) (.nil)) (.node 367 7 3133 5 10 (.nil) (.nil))) (.node 370 7 3382 5 10 (.node 369 7 3374 5 10 (.nil) (.nil)) (.node 371 7 3386 5 10 (.nil) (.nil)))))))

def nmSub3 : CertBST := .node 434 7 4834 5 10 (.node 403 7 4231 5 10 (.node 387 7 3466 3 6 (.node 379 7 3421 4 8 (.node 375 7 3401 4 8 (.node 373 7 3394 5 10 (.nil) (.node 374 7 3400 5 10 (.nil) (.nil))) (.node 377 7 3412 5 10 (.node 376 7 3409 4 8 (.nil) (.nil)) (.node 378 7 3418 5 10 (.nil) (.nil)))) (.node 383 7 3442 5 10 (.node 381 7 3433 4 8 (.node 380 7 3424 5 10 (.nil) (.nil)) (.node 382 7 3439 4 8 (.nil) (.nil))) (.node 385 7 3457 4 8 (.node 384 7 3448 5 10 (.nil) (.nil)) (.node 386 7 3460 5 10 (.nil) (.nil))))) (.node 395 7 3547 4 8 (.node 391 7 3493 4 8 (.node 389 7 3484 5 10 (.node 388 7 3469 4 8 (.nil) (.nil)) (.node 390 7 3487 4 8 (.nil) (.nil))) (.node 393 7 3514 3 6 (.node 392 7 3511 4 8 (.nil) (.nil)) (.node 394 7 3538 3 6 (.nil) (.nil)))) (.node 399 7 4211 5 10 (.node 397 7 3628 3 6 (.node 396 7 3574 3 6 (.nil) (.nil)) (.node 398 7 3709 2 4 (.nil) (.nil))) (.node 401 7 4223 5 10 (.node 400 7 4219 5 10 (.nil) (.nil)) (.node 402 7 4229 5 10 (.nil) (.nil)))))) (.node 418 7 4324 5 10 (.node 410 7 4261 5 10 (.node 406 7 4246 5 10 (.node 404 7 4237 5 10 (.nil) (.node 405 7 4238 5 10 (.nil) (.nil))) (.node 408 7 4255 5 10 (.node 407 7 4249 5 10 (.nil) (.nil)) (.node 409 7 4258 5 10 (.nil) (.nil)))) (.node 414 7 4294 5 10 (.node 412 7 4279 5 10 (.node 411 7 4270 5 10 (.nil) (.nil)) (.node 413 7 4285 5 10 (.nil) (.nil))) (.node 416 7 4306 5 10 (.node 415 7 4297 5 10 (.nil) (.nil)) (.node 417 7 4321 5 10 (.nil) (.nil))))) (.node 426 7 4735 5 10 (.node 422 7 4697 5 10 (.node 420 7 4348 5 10 (.node 419 7 4330 5 10 (.nil) (.nil)) (.node 421 7 4384 5 10 (.nil) (.nil))) (.node 424 7 4717 5 10 (.node 423 7 4705 5 10 (.nil) (.nil)) (.node 425 7 4729 5 10 (.nil) (.nil)))) (.node 430 7 4783 5 10 (.node 428 7 4762 5 10 (.node 427 7 4753 5 10 (.nil) (.nil)) (.node 429 7 4765 5 10 (.nil) (.nil))) (.node 432 7 4807 5 10 (.node 431 7 4789 5 11 (.nil) (.nil)) (.node 433 7 4810 5 10 (.nil) (.nil))))))) (.node 465 7 5410 3 6 (.node 449 7 5080 5 10 (.node 441 7 5041 5 10 (.node 437 7 5021 5 10 (.node 435 7 4843 5 10 (.nil) (.node 436 7 4870 5 10 (.nil) (.nil))) (.node 439 7 5033 5 10 (.node 438 7 5029 5 10 (.nil) (.nil)) (.node 440 7 5039 5 10 (.nil) (.nil)))) (.node 445 7 5059 5 10 (.node 443 7 5048 5 10 (.node 442 7 5047 5 10 (.nil) (.nil)) (.node 444 7 5056 5 10 (.nil) (.nil))) (.node 447 7 5068 5 10 (.node 446 7 5065 5 10 (.nil) (.nil)) (.node 448 7 5071 5 10 (.nil) (.nil))))) (.node 457 7 5140 5 10 (.node 453 7 5107 5 10 (.node 451 7 5095 5 10 (.node 450 7 5089 5 10 (.nil) (.nil)) (.node 452 7 5104 5 10 (.nil) (.nil))) (.node 455 7 5131 5 10 (.node 454 7 5116 5 10 (.nil) (.nil)) (.node 456 7 5134 5 10 (.nil) (.nil)))) (.node 461 7 5215 3 6 (.node 459 7 5167 3 6 (.node 458 7 5158 5 10 (.nil) (.nil)) (.node 460 7 5194 5 10 (.nil) (.nil))) (.node 463 7 5275 3 6 (.node 462 7 5239 3 6 (.nil) (.nil)) (.node 464 7 5329 3 6 (.nil) (.nil)))))) (.node 481 7 6139 4 8 (.node 473 7 5980 4 8 (.node 469 7 5944 4 8 (.node 467 7 5920 4 8 (.node 466 7 5912 4 8 (.nil) (.nil)) (.node 468 7 5932 4 8 (.nil) (.nil))) (.node 471 7 5968 4 8 (.node 470 7 5950 4 8 (.nil) (.nil)) (.node 472 7 5977 4 8 (.nil) (.nil)))) (.node 477 7 6025 4 8 (.node 475 7 6004 4 8 (.node 474 7 5998 4 8 (.nil) (.nil)) (.node 476 7 6022 4 8 (.nil) (.nil))) (.node 479 7 6058 4 8 (.node 478 7 6049 4 8 (.nil) (.nil)) (.node 480 7 6085 4 8 (.nil) (.nil))))) (.node 489 7 6403 5 10 (.node 485 7 6349 5 10 (.node 483 7 6325 5 10 (.node 482 7 6317 5 10 (.nil) (.nil)) (.node 484 7 6337 5 10 (.nil) (.nil))) (.node 487 7 6373 5 10 (.node 486 7 6355 5 10 (.nil) (.nil)) (.node 488 7 6385 5 10 (.nil) (.nil)))) (.node 493 7 6454 5 10 (.node 491 7 6427 5 10 (.node 490 7 6409 5 10 (.nil) (.nil)) (.node 492 7 6430 5 10 (.nil) (.nil))) (.node 495 7 6544 5 10 (.node 494 7 6490 5 10 (.nil) (.nil)) (.node 496 8 128 1 2 (.nil) (.nil)))))))


def nmBST : CertBST :=
  .node 248 6 1769 3 6
    (.node 123 5 610 3 6 nmSub0 nmSub1)
    (.node 372 7 3392 5 10 nmSub2 nmSub3)


def ozSub0 : CertBST := .node 123 4 215 4 5 (.node 61 4 7 5 6 (.node 30 3 22 3 4 (.node 14 2 13 4 5 (.node 6 1 8 3 4 (.node 2 1 2 4 5 (.node 0 0 2 1 2 (.nil) (.node 1 1 1 1 2 (.nil) (.nil))) (.node 4 1 5 5 7 (.node 3 1 4 2 3 (.nil) (.nil)) (.node 5 1 7 3 4 (.nil) (.nil)))) (.node 10 2 5 4 5 (.node 8 2 2 1 2 (.node 7 2 1 5 6 (.nil) (.nil)) (.node 9 2 4 5 6 (.nil) (.nil))) (.node 12 2 8 3 4 (.node 11 2 7 5 7 (.nil) (.nil)) (.node 13 2 11 2 3 (.nil) (.nil))))) (.node 22 2 26 4 5 (.node 18 2 20 3 4 (.node 16 2 16 3 4 (.node 15 2 14 4 5 (.nil) (.nil)) (.node 17 2 17 2 3 (.nil) (.nil))) (.node 20 2 23 3 4 (.node 19 2 22 5 6 (.nil) (.nil)) (.node 21 2 25 4 5 (.nil) (.nil)))) (.node 26 3 10 5 6 (.node 24 3 5 3 4 (.node 23 3 4 1 2 (.nil) (.nil)) (.node 25 3 7 2 3 (.nil) (.nil))) (.node 28 3 16 4 5 (.node 27 3 13 4 5 (.nil) (.nil)) (.node 29 3 19 5 7 (.nil) (.nil)))))) (.node 45 3 52 5 6 (.node 37 3 37 4 5 (.node 33 3 28 4 5 (.node 31 3 25 5 6 (.nil) (.node 32 3 26 4 5 (.nil) (.nil))) (.node 35 3 32 4 5 (.node 34 3 31 2 3 (.nil) (.nil)) (.node 36 3 34 4 5 (.nil) (.nil)))) (.node 41 3 44 5 6 (.node 39 3 41 5 6 (.node 38 3 40 4 5 (.nil) (.nil)) (.node 40 3 43 5 7 (.nil) (.nil))) (.node 43 3 49 2 3 (.node 42 3 46 3 4 (.nil) (.nil)) (.node 44 3 50 5 6 (.nil) (.nil))))) (.node 53 3 70 3 4 (.node 49 3 61 3 4 (.node 47 3 58 3 4 (.node 46 3 56 5 6 (.nil) (.nil)) (.node 48 3 59 5 7 (.nil) (.nil))) (.node 51 3 64 5 6 (.node 50 3 62 5 6 (.nil) (.nil)) (.node 52 3 67 3 4 (.nil) (.nil)))) (.node 57 3 79 4 5 (.node 55 3 76 4 5 (.node 54 3 73 4 5 (.nil) (.nil)) (.node 56 3 77 4 5 (.nil) (.nil))) (.node 59 4 2 5 6 (.node 58 3 80 5 6 (.nil) (.nil)) (.node 60 4 5 5 6 (.nil) (.nil))))))) (.node 92 4 113 4 5 (.node 76 4 53 5 7 (.node 68 4 32 5 6 (.node 64 4 11 3 4 (.node 62 4 8 1 2 (.nil) (.node 63 4 10 3 4 (.nil) (.nil))) (.node 66 4 17 2 3 (.node 65 4 14 2 3 (.nil) (.nil)) (.node 67 4 26 5 6 (.nil) (.nil)))) (.node 72 4 44 4 5 (.node 70 4 41 4 5 (.node 69 4 35 4 5 (.nil) (.nil)) (.node 71 4 43 5 6 (.nil) (.nil))) (.node 74 4 50 5 6 (.node 73 4 47 5 6 (.nil) (.nil)) (.node 75 4 52 5 6 (.nil) (.nil))))) (.node 84 4 77 4 5 (.node 80 4 68 5 6 (.node 78 4 59 5 7 (.node 77 4 56 5 6 (.nil) (.nil)) (.node 79 4 62 3 4 (.nil) (.nil))) (.node 82 4 73 4 5 (.node 81 4 71 5 6 (.nil) (.nil)) (.node 83 4 74 4 5 (.nil) (.nil)))) (.node 88 4 92 4 5 (.node 86 4 89 2 3 (.node 85 4 80 4 5 (.nil) (.nil)) (.node 87 4 91 4 5 (.nil) (.nil))) (.node 90 4 98 4 5 (.node 89 4 95 4 5 (.nil) (.nil)) (.node 91 4 107 4 5 (.nil) (.nil)))))) (.node 107 4 163 5 6 (.node 99 4 134 3 4 (.node 95 4 119 5 6 (.node 93 4 116 4 5 (.nil) (.node 94 4 118 5 6 (.nil) (.nil))) (.node 97 4 125 5 7 (.node 96 4 122 5 7 (.nil) (.nil)) (.node 98 4 133 4 5 (.nil) (.nil)))) (.node 103 4 145 5 6 (.node 101 4 140 3 4 (.node 100 4 137 4 5 (.nil) (.nil)) (.node 102 4 143 2 3 (.nil) (.nil))) (.node 105 4 149 5 6 (.node 104 4 146 5 6 (.nil) (.nil)) (.node 106 4 152 5 6 (.nil) (.nil))))) (.node 115 4 182 5 6 (.node 111 4 173 5 7 (.node 109 4 170 3 4 (.node 108 4 164 5 6 (.nil) (.nil)) (.node 110 4 172 5 7 (.nil) (.nil))) (.node 113 4 179 3 4 (.node 112 4 176 3 4 (.nil) (.nil)) (.node 114 4 181 5 6 (.nil) (.nil)))) (.node 119 4 194 5 6 (.node 117 4 188 5 6 (.node 116 4 185 5 6 (.nil) (.nil)) (.node 118 4 193 5 6 (.nil) (.nil))) (.node 121 4 203 3 4 (.node 120 4 197 3 4 (.nil) (.nil)) (.node 122 4 206 3 4 (.nil) (.nil)))))))) (.node 185 5 286 4 5 (.node 154 5 121 5 6 (.node 138 5 20 3 4 (.node 130 4 235 5 6 (.node 126 4 226 4 5 (.node 124 4 221 4 5 (.nil) (.node 125 4 224 4 5 (.nil) (.nil))) (.node 128 4 230 4 5 (.node 127 4 227 4 5 (.nil) (.nil)) (.node 129 4 233 4 5 (.nil) (.nil)))) (.node 134 5 1 5 6 (.node 132 4 239 5 6 (.node 131 4 236 5 6 (.nil) (.nil)) (.node 133 4 241 5 6 (.nil) (.nil))) (.node 136 5 14 5 6 (.node 135 5 7 5 6 (.nil) (.nil)) (.node 137 5 16 1 2 (.nil) (.nil))))) (.node 146 5 43 2 3 (.node 142 5 28 2 3 (.node 140 5 23 4 5 (.node 139 5 22 3 4 (.nil) (.nil)) (.node 141 5 25 3 4 (.nil) (.nil))) (.node 144 5 34 2 3 (.node 143 5 31 4 5 (.nil) (.nil)) (.node 145 5 37 3 4 (.nil) (.nil)))) (.node 150 5 97 4 5 (.node 148 5 82 5 6 (.node 147 5 70 5 6 (.nil) (.nil)) (.node 149 5 88 5 6 (.nil) (.nil))) (.node 152 5 115 4 5 (.node 151 5 109 4 5 (.nil) (.nil)) (.node 153 5 119 5 6 (.nil) (.nil)))))) (.node 169 5 196 5 6 (.node 161 5 148 5 6 (.node 157 5 133 5 6 (.node 155 5 124 4 5 (.nil) (.node 156 5 127 5 6 (.nil) (.nil))) (.node 159 5 142 5 6 (.node 158 5 136 5 6 (.nil) (.nil)) (.node 160 5 146 5 6 (.nil) (.nil)))) (.node 165 5 163 5 7 (.node 163 5 154 5 6 (.node 162 5 151 5 7 (.nil) (.nil)) (.node 164 5 160 5 6 (.nil) (.nil))) (.node 167 5 178 3 4 (.node 166 5 169 5 7 (.nil) (.nil)) (.node 168 5 190 5 6 (.nil) (.nil))))) (.node 177 5 232 4 5 (.node 173 5 214 4 5 (.node 171 5 209 4 5 (.node 170 5 205 5 6 (.nil) (.nil)) (.node 172 5 211 4 5 (.nil) (.nil))) (.node 175 5 223 4 5 (.node 174 5 217 4 5 (.nil) (.nil)) (.node 176 5 226 4 5 (.nil) (.nil)))) (.node 181 5 268 4 5 (.node 179 5 263 4 5 (.node 178 5 259 2 3 (.nil) (.nil)) (.node 180 5 265 4 5 (.nil) (.nil))) (.node 183 5 277 4 5 (.node 182 5 271 4 5 (.nil) (.nil)) (.node 184 5 280 4 5 (.nil) (.nil))))))) (.node 216 5 479 5 6 (.node 200 5 388 5 6 (.node 192 5 347 5 6 (.node 188 5 331 4 5 (.node 186 5 313 4 5 (.nil) (.node 187 5 325 4 5 (.nil) (.nil))) (.node 190 5 344 5 6 (.node 189 5 340 4 5 (.nil) (.nil)) (.node 191 5 346 5 6 (.nil) (.nil)))) (.node 196 5 358 5 7 (.node 194 5 352 5 7 (.node 193 5 349 5 6 (.nil) (.nil)) (.node 195 5 355 5 6 (.nil) (.nil))) (.node 198 5 367 5 7 (.node 197 5 361 5 6 (.nil) (.nil)) (.node 199 5 386 5 6 (.nil) (.nil))))) (.node 208 5 421 2 3 (.node 204 5 397 4 5 (.node 202 5 391 4 5 (.node 201 5 389 4 5 (.nil) (.nil)) (.node 203 5 394 3 4 (.nil) (.nil))) (.node 206 5 406 3 4 (.node 205 5 403 4 5 (.nil) (.nil)) (.node 207 5 412 3 4 (.nil) (.nil)))) (.node 212 5 433 5 6 (.node 210 5 427 5 6 (.node 209 5 425 5 6 (.nil) (.nil)) (.node 211 5 430 5 6 (.nil) (.nil))) (.node 214 5 442 5 6 (.node 213 5 439 5 6 (.nil) (.nil)) (.node 215 5 448 5 6 (.nil) (.nil)))))) (.node 232 5 533 5 6 (.node 224 5 508 5 7 (.node 220 5 490 5 6 (.node 218 5 482 5 6 (.node 217 5 481 5 6 (.nil) (.nil)) (.node 219 5 484 5 6 (.nil) (.nil))) (.node 222 5 502 3 4 (.node 221 5 496 5 6 (.nil) (.nil)) (.node 223 5 506 5 7 (.nil) (.nil)))) (.node 228 5 517 5 6 (.node 226 5 511 5 7 (.node 225 5 509 5 6 (.nil) (.nil)) (.node 227 5 514 3 4 (.nil) (.nil))) (.node 230 5 523 5 7 (.node 229 5 520 3 4 (.nil) (.nil)) (.node 231 5 529 3 4 (.nil) (.nil))))) (.node 240 5 571 5 6 (.node 236 5 547 5 6 (.node 234 5 538 5 6 (.node 233 5 535 5 6 (.nil) (.nil)) (.node 235 5 541 5 6 (.nil) (.nil))) (.node 238 5 556 5 6 (.node 237 5 550 5 6 (.nil) (.nil)) (.node 239 5 569 5 6 (.nil) (.nil)))) (.node 244 5 583 3 4 (.node 242 5 574 5 6 (.node 241 5 572 5 6 (.nil) (.nil)) (.node 243 5 580 5 6 (.nil) (.nil))) (.node 246 5 595 3 4 (.node 245 5 586 5 6 (.nil) (.nil)) (.node 247 5 601 3 4 (.nil) (.nil))))))))

def ozSub1 : CertBST := .node 372 6 1138 5 6 (.node 310 6 410 5 6 (.node 279 6 50 3 4 (.node 263 5 703 5 6 (.node 255 5 673 4 5 (.node 251 5 655 4 5 (.node 249 5 637 4 5 (.nil) (.node 250 5 649 4 5 (.nil) (.nil))) (.node 253 5 668 4 5 (.node 252 5 664 4 5 (.nil) (.nil)) (.node 254 5 670 4 5 (.nil) (.nil)))) (.node 259 5 691 4 5 (.node 257 5 682 4 5 (.node 256 5 676 4 5 (.nil) (.nil)) (.node 258 5 685 4 5 (.nil) (.nil))) (.node 261 5 697 5 6 (.node 260 5 695 5 6 (.nil) (.nil)) (.node 262 5 700 5 6 (.nil) (.nil))))) (.node 271 6 28 5 6 (.node 267 5 715 5 6 (.node 265 5 712 5 6 (.node 264 5 709 5 6 (.nil) (.nil)) (.node 266 5 713 5 6 (.nil) (.nil))) (.node 269 5 727 5 6 (.node 268 5 721 5 6 (.nil) (.nil)) (.node 270 6 5 5 6 (.nil) (.nil)))) (.node 275 6 44 3 4 (.node 273 6 40 3 4 (.node 272 6 32 1 2 (.nil) (.nil)) (.node 274 6 43 5 6 (.nil) (.nil))) (.node 277 6 47 5 6 (.node 276 6 46 4 5 (.nil) (.nil)) (.node 278 6 49 4 5 (.nil) (.nil)))))) (.node 294 6 230 5 6 (.node 286 6 74 3 4 (.node 282 6 59 3 4 (.node 280 6 53 4 5 (.nil) (.node 281 6 56 2 3 (.nil) (.nil))) (.node 284 6 65 4 5 (.node 283 6 62 4 5 (.nil) (.nil)) (.node 285 6 68 2 3 (.nil) (.nil)))) (.node 290 6 95 3 4 (.node 288 6 83 3 4 (.node 287 6 77 4 5 (.nil) (.nil)) (.node 289 6 86 2 3 (.nil) (.nil))) (.node 292 6 194 5 6 (.node 291 6 113 2 3 (.nil) (.nil)) (.node 293 6 218 5 6 (.nil) (.nil))))) (.node 302 6 347 5 6 (.node 298 6 311 4 5 (.node 296 6 275 4 5 (.node 295 6 248 5 6 (.nil) (.nil)) (.node 297 6 299 4 5 (.nil) (.nil))) (.node 300 6 337 5 6 (.node 299 6 329 4 5 (.nil) (.nil)) (.node 301 6 341 5 6 (.nil) (.nil)))) (.node 306 6 371 5 6 (.node 304 6 356 4 5 (.node 303 6 353 5 6 (.nil) (.nil)) (.node 305 6 365 5 6 (.nil) (.nil))) (.node 308 6 383 5 6 (.node 307 6 380 5 6 (.nil) (.nil)) (.node 309 6 392 5 6 (.nil) (.nil))))))) (.node 341 6 779 4 5 (.node 325 6 572 5 6 (.node 317 6 452 5 6 (.node 313 6 428 5 6 (.node 311 6 418 5 6 (.nil) (.node 312 6 422 5 6 (.nil) (.nil))) (.node 315 6 437 5 7 (.node 314 6 434 5 6 (.nil) (.nil)) (.node 316 6 446 5 6 (.nil) (.nil)))) (.node 321 6 491 5 7 (.node 319 6 464 5 6 (.node 318 6 461 5 7 (.nil) (.nil)) (.node 320 6 473 5 7 (.nil) (.nil))) (.node 323 6 542 5 6 (.node 322 6 518 3 4 (.nil) (.nil)) (.node 324 6 554 5 6 (.nil) (.nil))))) (.node 333 6 641 4 5 (.node 329 6 617 4 5 (.node 327 6 607 4 5 (.node 326 6 599 5 6 (.nil) (.nil)) (.node 328 6 611 4 5 (.nil) (.nil))) (.node 331 6 626 4 5 (.node 330 6 623 4 5 (.nil) (.nil)) (.node 332 6 635 4 5 (.nil) (.nil)))) (.node 337 6 680 4 5 (.node 335 6 653 4 5 (.node 334 6 650 4 5 (.nil) (.nil)) (.node 336 6 662 4 5 (.nil) (.nil))) (.node 339 6 769 4 5 (.node 338 6 761 2 3 (.nil) (.nil)) (.node 340 6 773 4 5 (.nil) (.nil)))))) (.node 356 6 1016 5 6 (.node 348 6 824 4 5 (.node 344 6 797 4 5 (.node 342 6 785 4 5 (.nil) (.node 343 6 788 4 5 (.nil) (.nil))) (.node 346 6 812 4 5 (.node 345 6 803 4 5 (.nil) (.nil)) (.node 347 6 815 4 5 (.nil) (.nil)))) (.node 352 6 959 4 5 (.node 350 6 923 4 5 (.node 349 6 842 4 5 (.nil) (.nil)) (.node 351 6 947 4 5 (.nil) (.nil))) (.node 354 6 1004 4 5 (.node 353 6 977 4 5 (.nil) (.nil)) (.node 355 6 1012 5 6 (.nil) (.nil))))) (.node 364 6 1037 5 6 (.node 360 6 1025 5 6 (.node 358 6 1021 5 6 (.node 357 6 1018 5 6 (.nil) (.nil)) (.node 359 6 1022 5 6 (.nil) (.nil))) (.node 362 6 1031 5 6 (.node 361 6 1028 5 7 (.nil) (.nil)) (.node 363 6 1034 5 6 (.nil) (.nil)))) (.node 368 6 1055 5 6 (.node 366 6 1046 5 6 (.node 365 6 1040 5 7 (.nil) (.nil)) (.node 367 6 1049 5 6 (.nil) (.nil))) (.node 370 6 1067 5 6 (.node 369 6 1058 5 7 (.nil) (.nil)) (.node 371 6 1085 5 7 (.nil) (.nil)))))))) (.node 434 6 1589 5 6 (.node 403 6 1423 5 6 (.node 387 6 1202 3 4 (.node 379 6 1160 5 6 (.node 375 6 1147 4 5 (.node 373 6 1142 5 6 (.nil) (.node 374 6 1144 5 6 (.nil) (.nil))) (.node 377 6 1151 4 5 (.node 376 6 1148 5 6 (.nil) (.nil)) (.node 378 6 1157 4 5 (.nil) (.nil)))) (.node 383 6 1175 4 5 (.node 381 6 1166 3 4 (.node 380 6 1163 4 5 (.nil) (.nil)) (.node 382 6 1172 5 6 (.nil) (.nil))) (.node 385 6 1190 3 4 (.node 384 6 1181 4 5 (.nil) (.nil)) (.node 386 6 1193 4 5 (.nil) (.nil))))) (.node 395 6 1283 5 6 (.node 391 6 1259 5 6 (.node 389 6 1247 2 3 (.node 388 6 1220 3 4 (.nil) (.nil)) (.node 390 6 1255 5 6 (.nil) (.nil))) (.node 393 6 1271 5 6 (.node 392 6 1265 5 6 (.nil) (.nil)) (.node 394 6 1274 5 6 (.nil) (.nil)))) (.node 399 6 1310 5 6 (.node 397 6 1298 5 6 (.node 396 6 1289 5 6 (.nil) (.nil)) (.node 398 6 1301 5 6 (.nil) (.nil))) (.node 401 6 1417 5 6 (.node 400 6 1328 5 6 (.nil) (.nil)) (.node 402 6 1421 5 6 (.nil) (.nil)))))) (.node 418 6 1507 5 6 (.node 410 6 1451 5 6 (.node 406 6 1430 5 6 (.node 404 6 1426 5 6 (.nil) (.node 405 6 1427 5 6 (.nil) (.nil))) (.node 408 6 1439 5 6 (.node 407 6 1436 5 6 (.nil) (.nil)) (.node 409 6 1442 5 6 (.nil) (.nil)))) (.node 414 6 1490 3 4 (.node 412 6 1460 5 6 (.node 411 6 1454 5 6 (.nil) (.nil)) (.node 413 6 1472 5 6 (.nil) (.nil))) (.node 416 6 1502 5 7 (.node 415 6 1498 5 7 (.nil) (.nil)) (.node 417 6 1504 5 6 (.nil) (.nil))))) (.node 426 6 1532 5 7 (.node 422 6 1517 5 7 (.node 420 6 1511 5 6 (.node 419 6 1508 5 7 (.nil) (.nil)) (.node 421 6 1514 3 4 (.nil) (.nil))) (.node 424 6 1523 5 6 (.node 423 6 1520 5 6 (.nil) (.nil)) (.node 425 6 1526 3 4 (.nil) (.nil)))) (.node 430 6 1553 5 7 (.node 428 6 1541 5 7 (.node 427 6 1535 5 6 (.nil) (.nil)) (.node 429 6 1544 3 4 (.nil) (.nil))) (.node 432 6 1579 5 6 (.node 431 6 1571 3 4 (.nil) (.nil)) (.node 433 6 1583 5 6 (.nil) (.nil))))))) (.node 465 6 1976 4 5 (.node 449 6 1706 5 6 (.node 441 6 1634 5 6 (.node 437 6 1607 5 6 (.node 435 6 1595 5 6 (.nil) (.node 436 6 1598 5 6 (.nil) (.nil))) (.node 439 6 1622 5 6 (.node 438 6 1613 5 6 (.nil) (.nil)) (.node 440 6 1625 5 6 (.nil) (.nil)))) (.node 445 6 1693 5 6 (.node 443 6 1687 5 6 (.node 442 6 1652 5 6 (.nil) (.nil)) (.node 444 6 1691 5 6 (.nil) (.nil))) (.node 447 6 1697 5 6 (.node 446 6 1696 5 6 (.nil) (.nil)) (.node 448 6 1700 5 6 (.nil) (.nil))))) (.node 457 6 1757 3 4 (.node 453 6 1724 5 6 (.node 451 6 1712 5 6 (.node 450 6 1709 5 6 (.nil) (.nil)) (.node 452 6 1721 5 6 (.nil) (.nil))) (.node 455 6 1733 3 4 (.node 454 6 1730 5 6 (.nil) (.nil)) (.node 456 6 1742 5 6 (.nil) (.nil)))) (.node 461 6 1895 4 5 (.node 459 6 1787 3 4 (.node 458 6 1769 3 4 (.nil) (.nil)) (.node 460 6 1814 3 4 (.nil) (.nil))) (.node 463 6 1931 4 5 (.node 462 6 1919 4 5 (.nil) (.nil)) (.node 464 6 1949 4 5 (.nil) (.nil)))))) (.node 481 6 2084 5 6 (.node 473 6 2027 4 5 (.node 469 6 2000 4 5 (.node 467 6 1988 4 5 (.node 466 6 1984 4 5 (.nil) (.nil)) (.node 468 6 1994 4 5 (.nil) (.nil))) (.node 471 6 2012 4 5 (.node 470 6 2003 4 5 (.nil) (.nil)) (.node 472 6 2018 4 5 (.nil) (.nil)))) (.node 477 6 2065 5 6 (.node 475 6 2039 4 5 (.node 474 6 2030 4 5 (.nil) (.nil)) (.node 476 6 2057 4 5 (.nil) (.nil))) (.node 479 6 2075 5 6 (.node 478 6 2069 5 6 (.nil) (.nil)) (.node 480 6 2081 5 6 (.nil) (.nil))))) (.node 489 6 2129 5 6 (.node 485 6 2111 5 6 (.node 483 6 2099 5 6 (.node 482 6 2093 5 6 (.nil) (.nil)) (.node 484 6 2108 5 6 (.nil) (.nil))) (.node 487 6 2120 5 6 (.node 486 6 2119 5 6 (.nil) (.nil)) (.node 488 6 2123 5 6 (.nil) (.nil)))) (.node 493 6 2162 5 6 (.node 491 6 2147 5 6 (.node 490 6 2135 5 6 (.nil) (.nil)) (.node 492 6 2153 5 6 (.nil) (.nil))) (.node 495 6 2174 5 6 (.node 494 6 2165 5 6 (.nil) (.nil)) (.node 496 7 64 1 2 (.nil) (.nil))))))))


def ozBST : CertBST :=
  .node 248 5 610 3 4 ozSub0 ozSub1


def witSub0 : WitBST := .node 41000 36137 119 109 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 119, 109)] (.node 32850 24065 38 28 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (2, 38, 28)] (.node 24610 17441 12 10 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (3, 12, 10)] (.node 16409 17177 6 5 [(2, 0, 0), (1, 0, 0), (3, 6, 5)] (.node 16390 22745 1 4 [(2, 0, 0), (1, 0, 0), (5, 1, 4)] (.node 8196 16553 0 0 [(2, 0, 0)] (.nil) (.node 16387 17291 4 6 [(1, 0, 0), (2, 2, 1), (3, 4, 6)] (.nil) (.nil))) (.node 16394 16865 5 3 [(2, 0, 0), (2, 5, 3)] (.node 16393 18881 3 2 [(2, 0, 0), (2, 5, 3), (3, 3, 2)] (.nil) (.nil)) (.node 16397 16667 2 1 [(1, 0, 0), (2, 2, 1)] (.nil) (.nil)))) (.node 24601 19643 15 20 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20)] (.node 24586 17387 9 17 [(1, 0, 0), (2, 2, 1), (2, 9, 17)] (.node 24582 31547 17 7 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (5, 17, 7)] (.nil) (.nil)) (.node 24595 16985 22 22 [(2, 0, 0), (1, 0, 0), (4, 22, 22)] (.nil) (.nil))) (.node 24604 19073 20 12 [(2, 0, 0), (2, 5, 3), (2, 20, 12)] (.node 24603 27905 18 9 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (3, 18, 9)] (.nil) (.nil)) (.node 24606 21767 8 16 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16)] (.nil) (.nil))))) (.node 24652 17273 16 13 [(2, 0, 0), (1, 0, 0), (2, 16, 13)] (.node 24621 38831 14 19 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (5, 14, 19)] (.node 24616 16487 7 8 [(1, 0, 0), (1, 0, 0), (2, 7, 8)] (.node 24615 21689 21 21 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (3, 21, 21)] (.nil) (.nil)) (.node 24619 20171 11 15 [(1, 0, 0), (2, 2, 1), (4, 11, 15)] (.nil) (.nil))) (.node 24639 24875 10 14 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (3, 10, 14)] (.node 24634 16457 19 18 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18)] (.nil) (.nil)) (.node 24651 40649 13 11 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (5, 13, 11)] (.nil) (.nil)))) (.node 32802 36203 34 37 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (3, 34, 37)] (.node 32787 27707 35 57 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (4, 35, 57)] (.node 32772 19211 36 38 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (2, 36, 38)] (.nil) (.nil)) (.node 32798 22703 26 24 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24)] (.nil) (.nil))) (.node 32820 63305 40 29 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (3, 40, 29)] (.node 32813 58655 24 41 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (5, 24, 41)] (.nil) (.nil)) (.node 32844 18683 29 43 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43)] (.nil) (.nil)))))) (.node 32933 23561 54 35 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (3, 54, 35)] (.node 32880 16481 37 27 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (3, 37, 27)] (.node 32859 17735 28 25 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25)] (.node 32855 37415 50 46 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (5, 50, 46)] (.nil) (.node 32858 60473 58 58 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (3, 58, 58)] (.nil) (.nil))) (.node 32874 21287 27 42 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42)] (.node 32871 21665 53 30 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30)] (.nil) (.nil)) (.node 32876 51371 30 50 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (3, 30, 50)] (.nil) (.nil)))) (.node 32912 16583 41 32 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (3, 41, 32)] (.node 32889 17135 25 23 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23)] (.node 32886 19769 52 49 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49)] (.nil) (.nil)) (.node 32904 20825 23 40 [(2, 0, 0), (1, 0, 0), (4, 22, 22), (2, 23, 40)] (.nil) (.nil))) (.node 32916 28265 51 47 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47)] (.node 32915 56225 47 44 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (3, 47, 44)] (.nil) (.nil)) (.node 32922 36299 32 31 [(1, 0, 0), (2, 2, 1), (4, 11, 15), (2, 32, 31)] (.nil) (.nil))))) (.node 32987 19817 39 48 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (5, 39, 48)] (.node 32969 39035 33 56 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (3, 33, 56)] (.node 32943 18569 45 34 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34)] (.node 32937 28715 31 51 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (4, 31, 51)] (.nil) (.nil)) (.node 32958 16811 44 53 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53)] (.nil) (.nil))) (.node 32976 33569 49 45 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (4, 49, 45)] (.node 32973 17543 43 33 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (4, 43, 33)] (.nil) (.nil)) (.node 32979 28313 57 55 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (2, 57, 55)] (.nil) (.nil)))) (.node 33005 59867 46 39 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (5, 46, 39)] (.node 32991 50561 48 26 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (3, 48, 26)] (.node 32988 19163 42 52 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52)] (.nil) (.nil)) (.node 32994 24521 56 36 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (4, 56, 36)] (.nil) (.nil))) (.node 40982 52313 60 97 [(2, 0, 0), (1, 0, 0), (4, 22, 22), (1, 22, 22), (2, 60, 97)] (.node 33009 20729 55 54 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (3, 55, 54)] (.nil) (.nil)) (.node 40994 56903 97 83 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (3, 97, 83)] (.nil) (.nil))))))) (.node 41297 23393 123 79 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79)] (.node 41141 31481 133 132 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (4, 133, 132)] (.node 41071 24809 124 87 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (3, 124, 87)] (.node 41044 107873 109 103 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (3, 109, 103)] (.node 41005 104639 61 61 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (5, 61, 61)] (.nil) (.node 41009 43211 77 81 [(1, 0, 0), (2, 2, 1), (4, 11, 15), (1, 11, 15), (2, 77, 81)] (.nil) (.nil))) (.node 41063 18539 102 122 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122)] (.node 41051 20015 67 65 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65)] (.nil) (.nil)) (.node 41068 34247 117 71 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (3, 117, 71)] (.nil) (.nil)))) (.node 41111 25211 107 59 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (4, 107, 59)] (.node 41090 65057 113 106 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (3, 12, 10), (2, 113, 106)] (.node 41084 34313 92 77 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (4, 92, 77)] (.nil) (.nil)) (.node 41108 27035 98 120 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 98, 120)] (.nil) (.nil))) (.node 41117 27977 128 90 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (2, 128, 90)] (.node 41114 40583 120 74 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (4, 43, 33), (2, 120, 74)] (.nil) (.nil)) (.node 41125 64859 78 126 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (3, 78, 126)] (.nil) (.nil))))) (.node 41231 25145 129 124 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (2, 129, 124)] (.node 41171 18875 82 129 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (2, 82, 129)] (.node 41165 28079 68 100 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (4, 68, 100)] (.node 41152 71465 88 110 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (5, 88, 110)] (.nil) (.nil)) (.node 41168 22379 74 116 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (4, 74, 116)] (.nil) (.nil))) (.node 41204 59393 114 68 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (2, 38, 28), (2, 114, 68)] (.node 41179 111515 104 94 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (5, 104, 94)] (.nil) (.nil)) (.node 41222 26663 99 84 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (4, 99, 84)] (.nil) (.nil)))) (.node 41279 18599 69 66 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66)] (.node 41266 65801 90 75 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (3, 90, 75)] (.node 41233 23327 63 63 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (3, 63, 63)] (.nil) (.nil)) (.node 41273 68903 116 108 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (3, 116, 108)] (.nil) (.nil))) (.node 41290 90479 94 118 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (5, 94, 118)] (.node 41285 40619 83 92 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (2, 83, 92)] (.nil) (.nil)) (.node 41293 105851 106 133 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (3, 106, 133)] (.nil) (.nil)))))) (.node 41450 20999 100 85 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (2, 100, 85)] (.node 41363 38561 110 104 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (3, 110, 104)] (.node 41324 17567 62 62 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62)] (.node 41312 22985 93 78 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (4, 56, 36), (2, 93, 78)] (.nil) (.node 41323 62969 131 130 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (3, 131, 130)] (.nil) (.nil))) (.node 41347 43823 65 98 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (3, 65, 98)] (.node 41339 63035 108 60 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (4, 35, 57), (2, 108, 60)] (.nil) (.nil)) (.node 41350 103019 72 114 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (3, 72, 114)] (.nil) (.nil)))) (.node 41402 20897 86 70 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (2, 86, 70)] (.node 41393 23495 70 101 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101)] (.node 41390 39305 125 88 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (3, 125, 88)] (.nil) (.nil)) (.node 41396 60203 75 117 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (3, 10, 14), (2, 75, 117)] (.nil) (.nil))) (.node 41405 19433 103 86 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86)] (.node 41404 42407 96 82 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (3, 96, 82)] (.nil) (.nil)) (.node 41444 30203 79 127 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (3, 79, 127)] (.nil) (.nil))))) (.node 41510 54539 76 80 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (2, 36, 38), (2, 76, 80)] (.node 41477 32897 111 67 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (3, 111, 67)] (.node 41459 19481 130 125 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (2, 130, 125)] (.node 41456 18185 121 112 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112)] (.nil) (.nil)) (.node 41471 100457 89 111 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (3, 89, 111)] (.nil) (.nil))) (.node 41498 42203 105 95 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (3, 105, 95)] (.node 41483 63641 59 96 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (2, 57, 55), (2, 59, 96)] (.nil) (.nil)) (.node 41504 36473 126 123 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (3, 126, 123)] (.nil) (.nil)))) (.node 41564 21371 101 121 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121)] (.node 41552 30575 64 64 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (3, 64, 64)] (.node 41513 34955 84 93 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (2, 84, 93)] (.nil) (.nil)) (.node 41558 27371 80 91 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (3, 80, 91)] (.nil) (.nil))) (.node 41591 27233 112 105 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (4, 112, 105)] (.node 41585 94793 91 76 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (3, 91, 76)] (.nil) (.nil)) (.node 41609 21167 95 119 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (3, 95, 119)] (.nil) (.nil)))))))

def witSub1 : WitBST := .node 49989 88367 196 241 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (2, 150, 145), (3, 196, 241)] (.node 49477 43463 206 176 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (2, 206, 176)] (.node 49255 36935 154 207 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (2, 154, 207)] (.node 41672 24539 81 128 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (4, 81, 128)] (.node 41630 39809 87 72 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (2, 87, 72)] (.node 41618 33641 127 89 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 127, 89)] (.nil) (.node 41621 16475 71 102 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102)] (.nil) (.nil))) (.node 41666 29159 66 99 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (3, 66, 99)] (.node 41642 91961 132 131 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (3, 132, 131)] (.nil) (.nil)) (.node 41669 33707 73 115 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (3, 73, 115)] (.nil) (.nil)))) (.node 49174 67643 223 135 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (4, 35, 57), (1, 35, 57), (2, 223, 135)] (.node 41683 39911 115 107 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (5, 115, 107)] (.node 41675 32225 85 69 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (3, 85, 69)] (.nil) (.nil)) (.node 41684 27641 122 113 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113)] (.nil) (.nil))) (.node 49186 70703 144 202 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (1, 67, 65), (3, 144, 202)] (.node 49182 107561 251 179 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178), (3, 251, 179)] (.nil) (.nil)) (.node 49210 92321 226 211 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (1, 53, 30), (3, 226, 211)] (.nil) (.nil))))) (.node 49357 18719 147 143 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (4, 147, 143)] (.node 49276 55643 218 195 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (4, 218, 195)] (.node 49270 67913 192 165 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (2, 128, 90), (2, 192, 165)] (.node 49263 49307 166 253 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208), (3, 166, 253)] (.nil) (.nil)) (.node 49273 26153 211 178 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178)] (.nil) (.nil))) (.node 49344 178715 212 190 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (5, 212, 190)] (.node 49306 92591 204 245 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (4, 68, 100), (2, 204, 245)] (.nil) (.nil)) (.node 49354 46361 261 252 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (1, 6, 5), (2, 261, 252)] (.nil) (.nil)))) (.node 49396 105131 161 237 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (2, 83, 92), (2, 161, 237)] (.node 49381 86657 228 147 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (1, 20, 12), (3, 228, 147)] (.node 49372 55913 185 226 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (1, 51, 47), (3, 185, 226)] (.nil) (.nil)) (.node 49390 19097 269 196 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (2, 57, 55), (1, 57, 55), (2, 269, 196)] (.nil) (.nil))) (.node 49425 64703 137 138 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (3, 137, 138)] (.node 49405 18785 178 151 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (2, 178, 151)] (.nil) (.nil)) (.node 49435 37259 176 189 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (1, 4, 6), (2, 176, 189)] (.nil) (.nil)))))) (.node 49690 93671 235 217 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (3, 66, 99), (3, 235, 217)] (.node 49567 99467 162 168 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (2, 84, 93), (2, 162, 168)] (.node 49515 173051 215 266 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (2, 209, 247), (3, 215, 266)] (.node 49485 136103 236 218 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (2, 152, 206), (3, 236, 218)] (.nil) (.node 49486 29417 247 227 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (2, 247, 227)] (.nil) (.nil))) (.node 49552 80993 229 213 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (3, 37, 27), (2, 229, 213)] (.node 49543 50249 187 162 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (1, 19, 18), (3, 187, 162)] (.nil) (.nil)) (.node 49560 130169 262 260 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (2, 249, 231), (3, 262, 260)] (.nil) (.nil)))) (.node 49597 17051 155 208 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208)] (.node 49588 105671 243 157 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (3, 41, 32), (2, 243, 157)] (.node 49579 173231 198 242 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (1, 26, 24), (3, 198, 242)] (.nil) (.nil)) (.node 49596 28271 142 201 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144), (3, 142, 201)] (.nil) (.nil))) (.node 49669 87467 158 234 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (1, 44, 53), (3, 158, 234)] (.node 49648 20315 207 246 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (2, 207, 246)] (.nil) (.nil)) (.node 49678 59105 177 150 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (3, 177, 150)] (.nil) (.nil))))) (.node 49825 161633 225 210 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (1, 123, 79), (3, 225, 210)] (.node 49759 49577 245 222 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 245, 222)] (.node 49732 106073 134 198 [(2, 0, 0), (1, 0, 0), (4, 22, 22), (1, 22, 22), (1, 22, 22), (2, 134, 198)] (.node 49729 31529 254 182 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 254, 182)] (.nil) (.nil)) (.node 49750 83783 200 173 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (1, 28, 25), (3, 200, 173)] (.nil) (.nil))) (.node 49801 210719 141 200 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (3, 63, 63), (3, 141, 200)] (.node 49782 167657 183 225 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (2, 247, 227), (3, 183, 225)] (.nil) (.nil)) (.node 49810 22427 169 256 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (4, 169, 256)] (.nil) (.nil)))) (.node 49921 40475 203 244 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 203, 244)] (.node 49885 38921 191 164 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (3, 54, 35), (2, 191, 164)] (.node 49861 88007 239 154 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (1, 70, 101), (3, 239, 154)] (.nil) (.nil)) (.node 49894 69665 232 215 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (3, 12, 10), (1, 12, 10), (2, 232, 215)] (.nil) (.nil))) (.node 49972 25631 145 142 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142)] (.node 49930 94343 246 159 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (4, 43, 33), (1, 43, 33), (2, 246, 159)] (.nil) (.nil)) (.node 49987 125225 182 224 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 119, 109), (3, 182, 224)] (.nil) (.nil))))))) (.node 50434 23303 208 177 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (1, 8, 16), (2, 208, 177)] (.node 50233 113627 220 197 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (4, 81, 128), (2, 220, 197)] (.node 50100 205415 234 216 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (5, 234, 216)] (.node 50062 20987 219 268 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (4, 219, 268)] (.node 50011 76139 160 236 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (3, 34, 37), (2, 160, 236)] (.nil) (.node 50032 82343 240 220 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (4, 240, 220)] (.nil) (.nil))) (.node 50071 25865 257 184 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (2, 257, 184)] (.node 50065 64001 233 149 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (2, 38, 28), (1, 38, 28), (2, 233, 149)] (.nil) (.nil)) (.node 50092 28967 205 175 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (2, 205, 175)] (.nil) (.nil)))) (.node 50158 119561 186 161 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (1, 121, 112), (3, 186, 161)] (.node 50143 50543 148 204 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (4, 148, 204)] (.node 50107 76409 265 263 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (4, 265, 263)] (.nil) (.nil)) (.node 50152 16763 172 258 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (2, 172, 258)] (.nil) (.nil))) (.node 50211 125855 138 199 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (5, 138, 199)] (.node 50194 45935 195 240 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (3, 64, 64), (3, 195, 240)] (.nil) (.nil)) (.node 50227 27593 193 166 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (4, 56, 36), (1, 56, 36), (2, 193, 166)] (.nil) (.nil))))) (.node 50329 113897 188 228 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (4, 188, 228)] (.node 50271 199751 237 153 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (2, 154, 207), (3, 237, 153)] (.node 50242 23033 258 250 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (2, 258, 250)] (.node 50235 76769 224 209 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 250, 167), (3, 224, 209)] (.nil) (.nil)) (.node 50245 17855 136 137 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137)] (.nil) (.nil))) (.node 50314 23855 150 145 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (2, 150, 145)] (.node 50284 156779 157 233 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (1, 102, 122), (3, 157, 233)] (.nil) (.nil)) (.node 50323 63083 173 187 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (2, 173, 187)] (.nil) (.nil)))) (.node 50365 20135 199 172 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (1, 69, 66), (3, 199, 172)] (.node 50353 64811 163 238 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (3, 10, 14), (1, 10, 14), (2, 163, 238)] (.node 50344 17033 253 181 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (1, 45, 34), (3, 253, 181)] (.nil) (.nil)) (.node 50362 47777 179 152 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (2, 179, 152)] (.nil) (.nil))) (.node 50404 107963 222 134 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (2, 82, 129), (2, 222, 134)] (.node 50397 40361 181 223 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (5, 181, 223)] (.nil) (.nil)) (.node 50425 57083 168 255 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (1, 29, 43), (3, 168, 255)] (.nil) (.nil)))))) (.node 50686 60521 256 183 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (2, 256, 183)] (.node 50536 34607 201 243 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (4, 201, 243)] (.node 50485 22439 152 206 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (2, 152, 206)] (.node 50443 19337 248 229 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (2, 248, 229)] (.nil) (.node 50449 65081 267 265 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (2, 129, 124), (2, 267, 265)] (.nil) (.nil))) (.node 50515 112505 255 249 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (3, 255, 249)] (.node 50506 194267 216 193 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (1, 42, 52), (3, 216, 193)] (.nil) (.nil)) (.node 50524 59147 164 169 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (2, 36, 38), (1, 36, 38), (2, 164, 169)] (.nil) (.nil)))) (.node 50604 157679 194 239 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (5, 194, 239)] (.node 50587 19439 143 141 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (3, 143, 141)] (.node 50568 34697 184 160 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (2, 248, 229), (3, 184, 160)] (.nil) (.nil)) (.node 50596 54251 170 186 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (3, 170, 186)] (.nil) (.nil))) (.node 50620 59417 268 194 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (2, 130, 125), (2, 268, 194)] (.node 50605 34811 209 247 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (2, 209, 247)] (.nil) (.nil)) (.node 50655 200831 135 136 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 271, 272), (5, 135, 136)] (.nil) (.nil))))) (.node 50785 16505 249 231 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (2, 249, 231)] (.node 50758 18023 146 203 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (3, 146, 203)] (.node 50704 42113 180 155 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (2, 180, 155)] (.node 50694 71915 156 232 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (2, 210, 248), (3, 156, 232)] (.nil) (.nil)) (.node 50722 145721 264 262 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (1, 52, 49), (3, 264, 262)] (.nil) (.nil))) (.node 50775 76007 197 171 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146), (3, 197, 171)] (.node 50767 51419 171 257 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (2, 171, 257)] (.nil) (.nil)) (.node 50782 23009 227 212 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (4, 227, 212)] (.nil) (.nil)))) (.node 50929 20591 149 144 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144)] (.node 50866 47819 165 170 [(1, 0, 0), (2, 2, 1), (4, 11, 15), (1, 11, 15), (1, 11, 15), (2, 165, 170)] (.node 50818 47687 241 156 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (4, 241, 156)] (.nil) (.nil)) (.node 50916 109403 214 192 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (2, 207, 246), (3, 214, 192)] (.nil) (.nil))) (.node 50959 51689 252 180 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (1, 103, 86), (3, 252, 180)] (.node 50947 31979 210 248 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (2, 210, 248)] (.nil) (.nil)) (.node 50989 42023 242 221 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (4, 99, 84), (2, 242, 221)] (.nil) (.nil)))))))

def witSub2 : WitBST := .node 58434 80891 332 473 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (2, 209, 247), (2, 332, 473)] (.node 57549 110783 288 283 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (4, 288, 283)] (.node 51271 19175 153 146 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146)] (.node 51115 79241 189 163 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (4, 189, 163)] (.node 51040 91739 167 254 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (1, 71, 102), (3, 167, 254)] (.node 51019 78971 221 269 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (3, 33, 56), (2, 221, 269)] (.nil) (.node 51028 54857 259 185 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (2, 259, 185)] (.nil) (.nil))) (.node 51100 30383 151 205 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (2, 151, 205)] (.node 51064 36089 266 264 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (3, 55, 54), (2, 266, 264)] (.nil) (.nil)) (.node 51109 45755 174 259 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (1, 15, 20), (2, 174, 259)] (.nil) (.nil)))) (.node 51199 52025 260 251 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (2, 260, 251)] (.node 51124 109985 230 214 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (2, 86, 70), (2, 230, 214)] (.node 51121 66971 213 191 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 98, 120), (3, 213, 191)] (.nil) (.nil)) (.node 51160 36359 244 158 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (2, 100, 85), (2, 244, 158)] (.nil) (.nil))) (.node 51241 18155 159 235 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (4, 159, 235)] (.node 51202 36767 139 139 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (3, 139, 139)] (.nil) (.nil)) (.node 51262 24359 238 219 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (1, 27, 42), (3, 238, 219)] (.nil) (.nil))))) (.node 57402 61547 311 434 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (1, 102, 122), (1, 102, 122), (3, 311, 434)] (.node 51295 104321 231 148 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (2, 87, 72), (2, 231, 148)] (.node 51286 73577 190 230 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 127, 89), (2, 190, 230)] (.node 51280 42923 175 188 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (2, 175, 188)] (.nil) (.nil)) (.node 51292 61307 217 267 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (1, 101, 121), (3, 217, 267)] (.nil) (.nil))) (.node 51322 49127 202 174 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (4, 202, 174)] (.node 51298 36833 250 167 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 250, 167)] (.nil) (.nil)) (.node 51337 18425 263 261 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (1, 122, 113), (3, 263, 261)] (.nil) (.nil)))) (.node 57498 61727 297 382 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (4, 147, 143), (2, 297, 382)] (.node 57447 24623 302 290 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (1, 67, 65), (2, 302, 290)] (.node 57435 61481 461 421 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178), (2, 461, 421)] (.nil) (.nil)) (.node 57492 67721 470 343 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (1, 45, 34), (1, 45, 34), (3, 470, 343)] (.nil) (.nil))) (.node 57534 209249 429 396 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (2, 178, 151), (2, 429, 396)] (.node 57519 98465 343 299 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (1, 53, 30), (2, 343, 299)] (.nil) (.nil)) (.node 57536 381287 437 401 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (5, 437, 401)] (.nil) (.nil)))))) (.node 58005 62057 475 347 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (1, 51, 47), (2, 475, 347)] (.node 57762 160523 322 325 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (2, 36, 38), (1, 36, 38), (1, 36, 38), (2, 322, 325)] (.node 57627 24839 395 337 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (1, 8, 16), (1, 8, 16), (2, 395, 337)] (.node 57582 209339 420 495 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (2, 82, 129), (1, 82, 129), (2, 420, 495)] (.nil) (.node 57588 135623 454 306 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (2, 206, 176), (2, 454, 306)] (.nil) (.nil))) (.node 57678 52379 393 457 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208), (2, 393, 457)] (.node 57677 221807 371 445 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144), (2, 299, 288), (3, 371, 445)] (.nil) (.nil)) (.node 57735 295643 407 362 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (1, 42, 52), (1, 42, 52), (3, 407, 362)] (.nil) (.nil)))) (.node 57870 104939 330 350 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (3, 330, 350)] (.node 57780 135983 384 453 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (3, 65, 98), (2, 384, 453)] (.node 57777 172841 359 426 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 254, 182), (2, 359, 426)] (.nil) (.nil)) (.node 57828 332681 352 312 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (2, 248, 229), (1, 248, 229), (3, 352, 312)] (.nil) (.nil))) (.node 57906 160793 493 365 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (2, 130, 125), (1, 130, 125), (2, 493, 365)] (.node 57882 62447 370 444 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (3, 143, 141), (3, 370, 444)] (.nil) (.nil)) (.node 57921 86555 327 469 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (4, 327, 469)] (.nil) (.nil))))) (.node 58238 407177 351 311 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (1, 45, 34), (2, 463, 429), (3, 351, 311)] (.node 58113 92519 294 381 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (3, 294, 381)] (.node 58032 92801 344 304 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (1, 20, 12), (2, 344, 304)] (.node 58017 369899 310 433 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (2, 210, 248), (1, 210, 248), (3, 310, 433)] (.nil) (.nil)) (.node 58059 247097 486 481 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (1, 52, 49), (1, 52, 49), (3, 486, 481)] (.nil) (.nil))) (.node 58164 17087 285 281 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (2, 285, 281)] (.node 58149 124385 427 395 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (3, 85, 69), (2, 427, 395)] (.nil) (.nil)) (.node 58203 50759 452 305 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (3, 97, 83), (2, 452, 305)] (.nil) (.nil)))) (.node 58299 50939 411 490 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (1, 29, 43), (4, 411, 490)] (.node 58275 149195 323 326 [(1, 0, 0), (2, 2, 1), (4, 11, 15), (1, 11, 15), (1, 11, 15), (1, 11, 15), (2, 323, 326)] (.node 58254 210599 448 409 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (1, 69, 66), (4, 448, 409)] (.nil) (.nil)) (.node 58292 136943 369 443 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (1, 25, 23), (5, 369, 443)] (.nil) (.nil))) (.node 58350 210779 404 360 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (2, 207, 246), (1, 207, 246), (3, 404, 360)] (.node 58344 43943 388 333 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (2, 152, 206), (2, 388, 333)] (.nil) (.nil)) (.node 58427 51179 309 432 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (2, 397, 460), (3, 309, 432)] (.nil) (.nil))))))) (.node 59394 90047 274 275 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (1, 136, 137), (3, 274, 275)] (.node 58905 76649 364 430 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 127, 89), (1, 127, 89), (2, 364, 430)] (.node 58677 31343 299 288 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144), (2, 299, 288)] (.node 58569 38009 477 462 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (2, 249, 231), (2, 477, 462)] (.node 58518 56393 479 349 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (1, 19, 18), (2, 479, 349)] (.nil) (.node 58536 142427 326 468 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (1, 71, 102), (1, 71, 102), (3, 326, 468)] (.nil) (.nil))) (.node 58626 81071 304 386 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (1, 26, 24), (2, 304, 386)] (.node 58572 39161 490 485 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (3, 55, 54), (1, 55, 54), (2, 490, 485)] (.nil) (.nil)) (.node 58662 113057 432 399 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (2, 86, 70), (1, 86, 70), (2, 432, 399)] (.nil) (.nil)))) (.node 58779 111263 280 279 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (1, 62, 62), (3, 280, 279)] (.node 58728 88607 291 379 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142), (4, 291, 379)] (.node 58716 39431 458 309 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (2, 100, 85), (1, 100, 85), (2, 458, 309)] (.nil) (.nil)) (.node 58760 285275 402 358 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (1, 71, 102), (2, 394, 458), (3, 402, 358)] (.nil) (.nil))) (.node 58869 125735 445 407 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (1, 27, 42), (1, 27, 42), (3, 445, 407)] (.node 58812 39611 418 493 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (1, 15, 20), (2, 174, 259), (2, 418, 493)] (.nil) (.nil)) (.node 58896 93611 338 353 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (1, 44, 53), (2, 338, 353)] (.nil) (.nil))))) (.node 59151 99995 325 467 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208), (1, 155, 208), (3, 325, 467)] (.node 59007 199721 354 423 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178), (4, 354, 423)] (.node 58923 62177 465 322 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 465, 322)] (.node 58914 359291 409 489 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (1, 101, 121), (1, 101, 121), (3, 409, 489)] (.nil) (.nil)) (.node 58959 99815 385 332 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (3, 66, 99), (2, 385, 332)] (.nil) (.nil))) (.node 59136 187673 492 361 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (1, 6, 5), (2, 261, 252), (2, 492, 361)] (.node 59010 162863 380 451 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (1, 67, 65), (4, 380, 451)] (.nil) (.nil)) (.node 59139 37703 307 388 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (1, 28, 25), (2, 307, 388)] (.nil) (.nil)))) (.node 59292 20255 296 287 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (3, 63, 63), (2, 296, 287)] (.node 59189 63167 276 276 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (2, 285, 281), (3, 276, 276)] (.node 59166 26537 398 338 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 398, 338)] (.nil) (.nil)) (.node 59235 75497 473 345 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (2, 247, 227), (2, 473, 345)] (.nil) (.nil))) (.node 59364 69473 342 298 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (1, 123, 79), (2, 342, 298)] (.node 59328 384641 428 292 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (1, 20, 12), (1, 20, 12), (3, 428, 292)] (.nil) (.nil)) (.node 59379 151265 425 393 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (4, 425, 393)] (.nil) (.nil)))))) (.node 59850 33065 471 344 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 119, 109), (2, 471, 344)] (.node 59561 137243 324 466 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 308, 389), (3, 324, 466)] (.node 59472 94151 392 336 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (1, 70, 101), (2, 392, 336)] (.node 59409 87947 339 354 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (1, 4, 6), (1, 4, 6), (2, 339, 354)] (.nil) (.node 59433 77639 449 303 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (1, 28, 25), (4, 449, 303)] (.nil) (.nil))) (.node 59484 40871 442 406 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (2, 152, 206), (1, 152, 206), (3, 442, 406)] (.node 59478 114587 412 366 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (4, 169, 256), (2, 412, 366)] (.nil) (.nil)) (.node 59529 274427 406 488 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (2, 209, 247), (1, 209, 247), (3, 406, 488)] (.nil) (.nil)))) (.node 59652 17435 308 389 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 308, 389)] (.node 59607 102539 320 324 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (2, 84, 93), (1, 84, 93), (2, 320, 324)] (.node 59571 151625 358 315 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (1, 19, 18), (1, 19, 18), (3, 358, 315)] (.nil) (.nil)) (.node 59625 274607 377 449 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (1, 26, 24), (1, 26, 24), (3, 377, 449)] (.nil) (.nil))) (.node 59802 66041 488 483 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (2, 258, 250), (2, 488, 483)] (.node 59760 188843 313 436 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (1, 44, 53), (1, 44, 53), (3, 313, 436)] (.nil) (.nil)) (.node 59804 108671 272 273 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 271, 272), (3, 272, 273)] (.nil) (.nil))))) (.node 59994 66401 424 392 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (1, 123, 79), (1, 123, 79), (3, 424, 392)] (.node 59895 25769 459 414 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 459, 414)] (.node 59892 139937 430 397 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (2, 179, 152), (2, 430, 397)] (.node 59856 94511 301 384 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (2, 150, 145), (2, 301, 384)] (.nil) (.nil)) (.node 59894 115367 440 404 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (1, 69, 66), (2, 305, 387), (3, 440, 404)] (.nil) (.nil))) (.node 59946 66311 456 307 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (1, 8, 16), (2, 208, 177), (2, 456, 307)] (.node 59939 348923 405 486 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (1, 29, 43), (2, 396, 459), (3, 405, 486)] (.nil) (.nil)) (.node 59958 115487 284 376 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (3, 63, 63), (1, 63, 63), (3, 284, 376)] (.nil) (.nil)))) (.node 60138 65819 387 455 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 387, 455)] (.node 60084 140297 366 319 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (3, 54, 35), (1, 54, 35), (2, 366, 319)] (.node 60048 189383 447 302 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (1, 70, 101), (1, 70, 101), (3, 447, 302)] (.nil) (.nil)) (.node 60135 103529 362 428 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (2, 256, 183), (2, 362, 428)] (.nil) (.nil))) (.node 60237 226601 349 419 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 119, 109), (1, 119, 109), (3, 349, 419)] (.node 60189 113255 381 330 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (4, 381, 330)] (.nil) (.nil)) (.node 60240 189743 374 448 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (2, 150, 145), (1, 150, 145), (3, 374, 448)] (.nil) (.nil)))))))

def witSub3 : WitBST := .node 62118 119531 314 437 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (3, 80, 91), (2, 314, 437)] (.node 61029 163193 472 461 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (3, 472, 461)] (.node 60650 264239 372 446 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (1, 67, 65), (2, 302, 290), (3, 372, 446)] (.node 60573 30623 278 373 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (3, 139, 139), (3, 278, 373)] (.node 60368 189983 281 374 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142), (2, 295, 286), (3, 281, 374)] (.node 60354 165377 436 295 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (2, 38, 28), (1, 38, 28), (1, 38, 28), (2, 436, 295)] (.nil) (.node 60363 27401 476 348 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (1, 121, 112), (2, 476, 348)] (.nil) (.nil))) (.node 60471 52079 298 383 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (3, 64, 64), (2, 298, 383)] (.node 60417 177785 487 482 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (3, 126, 123), (2, 487, 482)] (.nil) (.nil)) (.node 60522 33695 290 284 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (4, 290, 284)] (.nil) (.nil)))) (.node 60609 374753 423 391 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 250, 167), (1, 250, 167), (3, 423, 391)] (.node 60597 128969 368 321 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (4, 56, 36), (1, 56, 36), (1, 56, 36), (2, 368, 321)] (.node 60594 82913 341 297 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 250, 167), (2, 341, 297)] (.nil) (.nil)) (.node 60606 18395 417 370 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (4, 81, 128), (1, 81, 128), (2, 417, 370)] (.nil) (.nil))) (.node 60624 24191 271 272 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 271, 272)] (.node 60612 141287 450 410 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (4, 202, 174), (2, 450, 410)] (.nil) (.nil)) (.node 60647 301097 347 417 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178), (2, 461, 421), (3, 347, 417)] (.nil) (.nil))))) (.node 60837 129419 319 323 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (1, 4, 6), (2, 176, 189), (2, 319, 323)] (.node 60741 64619 336 352 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (1, 102, 122), (2, 336, 352)] (.node 60702 107591 390 334 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (2, 154, 207), (2, 390, 334)] (.node 60663 104519 444 301 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (2, 154, 207), (1, 154, 207), (3, 444, 301)] (.nil) (.nil)) (.node 60708 141467 408 363 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208), (4, 408, 363)] (.nil) (.nil))) (.node 60786 166187 321 442 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (3, 10, 14), (1, 10, 14), (1, 10, 14), (2, 321, 442)] (.node 60750 18665 360 427 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (3, 124, 87), (2, 360, 427)] (.nil) (.nil)) (.node 60804 169127 379 329 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (1, 69, 66), (1, 69, 66), (3, 379, 329)] (.nil) (.nil)))) (.node 60930 166457 491 487 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (2, 129, 124), (1, 129, 124), (2, 491, 487)] (.node 60894 206075 328 470 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (1, 29, 43), (1, 29, 43), (3, 328, 470)] (.node 60852 141737 346 416 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 245, 222), (3, 346, 416)] (.nil) (.nil)) (.node 60921 20105 463 429 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (1, 45, 34), (2, 463, 429)] (.nil) (.nil))) (.node 60984 23207 305 387 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (1, 69, 66), (2, 305, 387)] (.node 60983 105119 275 372 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (1, 62, 62), (5, 275, 372)] (.nil) (.nil)) (.node 61019 56033 422 390 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 465, 322), (3, 422, 390)] (.nil) (.nil)))))) (.node 61650 20975 300 289 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (2, 300, 289)] (.node 61314 167177 363 317 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (2, 257, 184), (2, 363, 317)] (.node 61080 46505 469 342 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 469, 342)] (.node 61034 658175 270 271 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 496, 496), (5, 270, 271)] (.nil) (.node 61073 179015 443 300 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (1, 28, 25), (2, 307, 388), (3, 443, 300)] (.nil) (.nil))) (.node 61164 60155 396 459 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (1, 29, 43), (2, 396, 459)] (.node 61137 44783 287 282 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (1, 25, 23), (3, 287, 282)] (.nil) (.nil)) (.node 61262 216233 345 415 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (5, 345, 415)] (.nil) (.nil)))) (.node 61434 17273 464 431 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (2, 464, 431)] (.node 61407 102107 333 474 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (1, 42, 52), (2, 333, 474)] (.node 61368 93551 383 452 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (4, 148, 204), (2, 383, 452)] (.nil) (.nil)) (.node 61419 126695 376 328 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146), (1, 153, 146), (3, 376, 328)] (.nil) (.nil))) (.node 61593 40841 474 346 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (2, 248, 229), (2, 474, 346)] (.node 61503 204395 315 438 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (2, 173, 187), (2, 315, 438)] (.nil) (.nil)) (.node 61647 204665 485 480 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (4, 485, 480)] (.nil) (.nil))))) (.node 61836 45275 415 368 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (2, 171, 257), (2, 415, 368)] (.node 61740 45095 455 413 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (4, 99, 84), (1, 99, 84), (2, 455, 413)] (.node 61695 200681 468 341 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (1, 103, 86), (1, 103, 86), (3, 468, 341)] (.node 61677 57323 397 460 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (2, 397, 460)] (.nil) (.nil)) (.node 61701 65519 293 380 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (4, 293, 380)] (.nil) (.nil))) (.node 61785 82043 419 494 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (3, 33, 56), (1, 33, 56), (2, 419, 494)] (.node 61752 47135 282 280 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142), (1, 145, 142), (3, 282, 280)] (.nil) (.nil)) (.node 61829 163943 375 327 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (2, 306, 291), (3, 375, 327)] (.nil) (.nil)))) (.node 61938 168347 403 359 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 98, 120), (1, 98, 120), (3, 403, 359)] (.node 61920 96443 337 476 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (1, 15, 20), (1, 15, 20), (2, 337, 476)] (.node 61842 168167 446 408 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146), (4, 446, 408)] (.nil) (.nil)) (.node 61929 82313 361 316 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (3, 125, 88), (2, 361, 316)] (.nil) (.nil))) (.node 61980 45545 356 424 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (1, 103, 86), (4, 356, 424)] (.node 61971 78059 335 351 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (2, 210, 248), (2, 335, 351)] (.nil) (.nil)) (.node 62055 53561 480 464 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (1, 52, 49), (2, 480, 464)] (.nil) (.nil))))))) (.node 62963 157979 399 355 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (5, 399, 355)] (.node 62496 193967 389 456 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (4, 68, 100), (1, 68, 100), (2, 389, 456)] (.node 62298 70715 421 270 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (4, 35, 57), (1, 35, 57), (1, 35, 57), (2, 421, 270)] (.node 62163 19559 306 291 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (2, 306, 291)] (.node 62160 193337 489 484 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (2, 260, 251), (2, 489, 484)] (.nil) (.node 62162 84383 279 278 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (2, 292, 285), (3, 279, 278)] (.nil) (.nil))) (.node 62214 29927 303 385 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146), (2, 303, 385)] (.node 62199 107393 434 294 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (2, 87, 72), (1, 87, 72), (2, 434, 294)] (.nil) (.nil)) (.node 62262 119801 484 479 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (1, 122, 113), (1, 122, 113), (3, 484, 479)] (.nil) (.nil)))) (.node 62352 193697 426 394 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (1, 53, 30), (1, 53, 30), (3, 426, 394)] (.node 62316 121391 289 378 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (1, 67, 65), (1, 67, 65), (3, 289, 378)] (.node 62310 158249 467 340 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178), (1, 211, 178), (3, 467, 340)] (.nil) (.nil)) (.node 62348 242843 401 357 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208), (2, 393, 457), (3, 401, 357)] (.nil) (.nil))) (.node 62442 70985 367 320 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (2, 128, 90), (1, 128, 90), (2, 367, 320)] (.node 62367 402623 277 277 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (3, 137, 138), (3, 277, 277)] (.nil) (.nil)) (.node 62451 157019 413 367 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (3, 78, 126), (2, 413, 367)] (.nil) (.nil))))) (.node 62720 195497 466 339 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 398, 338), (3, 466, 339)] (.node 62598 120431 378 450 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144), (4, 378, 450)] (.node 62568 47897 481 465 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (1, 6, 5), (1, 6, 5), (2, 481, 465)] (.node 62553 83483 400 356 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 203, 244), (3, 400, 356)] (.nil) (.nil)) (.node 62595 353897 353 422 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (1, 51, 47), (1, 51, 47), (3, 353, 422)] (.nil) (.nil))) (.node 62631 108203 318 441 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (2, 83, 92), (1, 83, 92), (2, 318, 441)] (.node 62622 22169 494 369 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (2, 57, 55), (1, 57, 55), (1, 57, 55), (2, 494, 369)] (.nil) (.nil)) (.node 62637 17243 331 472 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (2, 207, 246), (2, 331, 472)] (.nil) (.nil)))) (.node 62877 34937 483 478 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (2, 249, 231), (1, 249, 231), (3, 483, 478)] (.node 62777 83903 273 274 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (1, 136, 137), (5, 273, 274)] (.node 62766 54761 462 425 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (1, 103, 86), (2, 462, 425)] (.nil) (.nil)) (.node 62865 182369 431 398 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (3, 37, 27), (1, 37, 27), (2, 431, 398)] (.nil) (.nil))) (.node 62919 108743 457 308 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (3, 41, 32), (1, 41, 32), (2, 457, 308)] (.node 62880 48671 295 286 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142), (2, 295, 286)] (.nil) (.nil)) (.node 62931 78959 286 377 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144), (1, 149, 144), (3, 286, 377)] (.nil) (.nil)))))) (.node 63432 97415 460 310 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (4, 43, 33), (1, 43, 33), (1, 43, 33), (2, 460, 310)] (.node 63162 36167 382 331 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (1, 28, 25), (1, 28, 25), (3, 382, 331)] (.node 63054 109793 340 296 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (3, 340, 296)] (.node 63009 45659 394 458 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (1, 71, 102), (2, 394, 458)] (.node 62970 71975 453 412 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (2, 205, 175), (2, 453, 412)] (.nil) (.nil)) (.node 63015 108923 416 492 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (2, 172, 258), (2, 416, 492)] (.nil) (.nil))) (.node 63135 207449 495 371 [(2, 0, 0), (1, 0, 0), (4, 22, 22), (1, 22, 22), (1, 22, 22), (1, 22, 22), (2, 495, 371)] (.node 63072 391655 441 405 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (3, 66, 99), (1, 66, 99), (3, 441, 405)] (.nil) (.nil)) (.node 63159 109193 357 314 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (1, 45, 34), (4, 357, 314)] (.nil) (.nil)))) (.node 63341 116207 283 375 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (2, 300, 289), (3, 283, 375)] (.node 63252 73115 329 471 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 98, 120), (2, 329, 471)] (.node 63210 269033 350 420 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (2, 247, 227), (1, 247, 227), (3, 350, 420)] (.nil) (.nil)) (.node 63287 109433 482 477 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (2, 464, 431), (3, 482, 477)] (.nil) (.nil))) (.node 63378 171041 435 400 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (3, 12, 10), (1, 12, 10), (1, 12, 10), (2, 435, 400)] (.node 63348 146411 312 435 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (4, 312, 435)] (.nil) (.nil)) (.node 63429 134273 433 293 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (2, 180, 155), (2, 433, 293)] (.nil) (.nil))))) (.node 63681 183899 410 364 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (1, 71, 102), (4, 410, 364)] (.node 63620 343529 348 418 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (1, 103, 86), (2, 462, 425), (3, 348, 418)] (.node 63495 38303 292 285 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (2, 292, 285)] (.node 63482 72935 439 403 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146), (2, 303, 385), (3, 439, 403)] (.nil) (.nil)) (.node 63585 183719 451 411 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (3, 96, 82), (2, 451, 411)] (.nil) (.nil))) (.node 63672 97865 365 318 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (2, 259, 185), (2, 365, 318)] (.node 63630 24059 414 491 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (3, 79, 127), (2, 414, 491)] (.nil) (.nil)) (.node 63675 30503 391 335 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (1, 27, 42), (2, 391, 335)] (.nil) (.nil)))) (.node 63774 24329 355 313 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (1, 121, 112), (1, 121, 112), (3, 355, 313)] (.node 63726 24239 386 454 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (2, 151, 205), (2, 386, 454)] (.node 63687 306791 438 402 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (3, 146, 203), (3, 438, 402)] (.nil) (.nil)) (.node 63765 67451 334 475 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (1, 101, 121), (2, 334, 475)] (.nil) (.nil))) (.node 63861 135083 316 439 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (2, 175, 188), (2, 316, 439)] (.node 63828 147311 373 447 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (3, 64, 64), (1, 64, 64), (3, 373, 447)] (.nil) (.nil)) (.node 63900 24569 478 463 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (1, 122, 113), (2, 478, 463)] (.nil) (.nil)))))))


def witBST : WitBST :=
  .node 50997 94751 140 140 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142), (3, 140, 140)]
    (.node 41615 51911 118 73 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (4, 118, 73)] witSub0 witSub1)
    (.node 60273 177515 317 440 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (3, 34, 37), (1, 34, 37), (2, 317, 440)] witSub2 witSub3)


inductive Pair3 where
  | pair (u1 u2 : Nat)


inductive Node9 where
  | mk (c0 c1 c2 : Pair3)


inductive Node81 where
  | mk (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Node9)


inductive Tree729 where
  | mk (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Node81)


@[inline] def lookupPair3 (p : Pair3) (r3 : Nat) : Nat :=
  match p with
  | .pair u1 u2 => bIf (Nat.beq r3 1) u1 (bIf (Nat.beq r3 2) u2 0)


@[inline] def lookupNode9 (n : Node9) (r9 : Nat) : Nat :=
  match n with
  | .mk c0 c1 c2 => lookupPair3 (sel3 c0 c1 c2 (r9 / 3)) (r9 % 3)


@[inline] def lookupNode81 (n : Node81) (r81 : Nat) : Nat :=
  match n with
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      lookupNode9 (sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 (r81 / 9)) (r81 % 9)


def lookupTree729 (tr : Tree729) (r729 : Nat) : Nat :=
  match tr with
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      lookupNode81 (sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 (r729 / 81)) (r729 % 81)


def checkPair3 (f : Nat → Nat → Bool) (base : Nat) : Pair3 → Bool
  | .pair u1 u2 => f (base + 1) u1 && f (base + 2) u2


def checkNode9 (f : Nat → Nat → Bool) (base : Nat) : Node9 → Bool
  | .mk c0 c1 c2 =>
      checkPair3 f base c0 && checkPair3 f (base + 3) c1 && checkPair3 f (base + 6) c2


def checkNode81 (f : Nat → Nat → Bool) (base : Nat) : Node81 → Bool
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      checkNode9 f base c0 &&
      checkNode9 f (base + 9) c1 &&
      checkNode9 f (base + 18) c2 &&
      checkNode9 f (base + 27) c3 &&
      checkNode9 f (base + 36) c4 &&
      checkNode9 f (base + 45) c5 &&
      checkNode9 f (base + 54) c6 &&
      checkNode9 f (base + 63) c7 &&
      checkNode9 f (base + 72) c8


def checkTree729 (f : Nat → Nat → Bool) (base : Nat) : Tree729 → Bool
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      checkNode81 f base c0 &&
      checkNode81 f (base + 81) c1 &&
      checkNode81 f (base + 162) c2 &&
      checkNode81 f (base + 243) c3 &&
      checkNode81 f (base + 324) c4 &&
      checkNode81 f (base + 405) c5 &&
      checkNode81 f (base + 486) c6 &&
      checkNode81 f (base + 567) c7 &&
      checkNode81 f (base + 648) c8


def codeRev (J packed b : Nat) : Nat :=
  (packed / 64 ^ (J - b)) % 64


@[inline] def minNat (a b : Nat) : Nat :=
  bIf (Nat.ble a b) a b


def checkAgesCap : Nat → Nat → Bool
  | packed, 0 => Nat.ble (packed % 64) 56
  | packed, k + 1 => Nat.ble (packed % 64) 56 && checkAgesCap (packed / 64) k


def unitMaxGainRev (D K : Nat) : Nat → Nat → Nat
  | 0, packed =>
      let c := packed % 64
      bIf (Nat.beq c 0) 0 (c + K * minNat D 1)
  | k + 1, packed =>
      let c := packed % 64
      let here := bIf (Nat.beq c 0) 0 (c + K * minNat D (k + 2))
      natMax here (unitMaxGainRev D K k (packed / 64))


def checkQ1RevTail : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, srcRem, dstRem =>
      let srcNext := srcRem / 64
      let c := srcNext % 64
      (Nat.beq c 0 || Nat.ble c (dstRem % 64)) &&
      checkQ1RevTail k srcNext (dstRem / 64)


def checkQ1Rev (J src dst : Nat) : Bool :=
  let dstJ := dst % 64
  let cJ := src % 64
  let src1 := src / 64
  let cJm1 := src1 % 64
  (Nat.beq cJ 0 || Nat.ble cJ dstJ) &&
  (Nat.beq cJm1 0 || Nat.ble cJm1 dstJ) &&
  checkQ1RevTail (J - 1) src1 (dst / 64)


def checkHighHRevTail (qCost : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, srcRem, dstRem =>
      let srcNext := srcRem / 64
      let sc := srcNext % 64
      let dc := dstRem % 64
      (Nat.beq sc 0 || (Nat.ble 1 dc && Nat.ble sc (dc + qCost))) &&
      checkHighHRevTail qCost k srcNext (dstRem / 64)


def checkHighHRev (D J K qCost src dst : Nat) : Bool :=
  let src1 := src / 64
  let scJ := natMax (src % 64) (src1 % 64)
  let dcJ := dst % 64
  (Nat.beq scJ 0 || (Nat.ble 1 dcJ && Nat.ble (scJ + D * K) (dcJ + qCost))) &&
  checkHighHRevTail qCost (J - 1) src1 (dst / 64)


def allowLagBool (D H h zf lag : Nat) : Bool :=
  Nat.ble h lag && Nat.ble (lag + 1) (h + D) &&
  !(Nat.ble (h + 1) lag && Nat.ble h H &&
    Nat.ble (minHTable (lag - h) (zf % 3 ^ (lag - h + 1))) h)


def countAllowedBelow (D H h zf : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => bIf (allowLagBool D H h zf b) 1 0 + countAllowedBelow D H h zf b


def countAllowedFrom (D H h zf start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => bIf (allowLagBool D H h zf start) 1 0 + countAllowedFrom D H h zf (start + 1) len


def checkSinglePassRevTail (D H K h zf qCost : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | k + 1, srcRem, dstRem, curPref, maxLhs =>
      let srcNext := srcRem / 64
      let sc := srcNext % 64
      let dcB := dstRem % 64
      let okEmpty := Nat.beq sc 0 || (Nat.ble 1 dcB && Nat.ble sc (dcB + qCost))
      bIf okEmpty
        (let maxLhs' := bIf (Nat.beq sc 0) maxLhs (natMax maxLhs (sc + K * curPref))
         let dstNext := dstRem / 64
         bIf (allowLagBool D H h zf k)
           (let curPref' := curPref - 1
            let dcLag := dstNext % 64
            (Nat.beq maxLhs' 0 || (Nat.ble 1 dcLag && Nat.ble maxLhs' (dcLag + K * curPref' + qCost))) &&
            checkSinglePassRevTail D H K h zf qCost k srcNext dstNext curPref' maxLhs')
           (checkSinglePassRevTail D H K h zf qCost k srcNext dstNext curPref maxLhs'))
        false


def checkSinglePassRev (D H J K h zf qCost src dst : Nat) : Bool :=
  let cntLtJ := countAllowedBelow D H h zf J
  let extrasJ := countAllowedFrom D H h zf J (D - 1)
  let src1 := src / 64
  let scJ := natMax (src % 64) (src1 % 64)
  let dcJ := dst % 64
  let okEmptyJ := Nat.beq scJ 0 || (Nat.ble 1 dcJ && Nat.ble (scJ + K * extrasJ) (dcJ + qCost))
  bIf okEmptyJ
    (let maxLhs1 := bIf (Nat.beq scJ 0) 0 (scJ + K * (cntLtJ + extrasJ))
     let dst1 := dst / 64
     bIf (allowLagBool D H h zf (J - 1))
       (let cnt1 := cntLtJ - 1
        let dcLag := dst1 % 64
        (Nat.beq maxLhs1 0 || (Nat.ble 1 dcLag && Nat.ble maxLhs1 (dcLag + K * cnt1 + qCost))) &&
        checkSinglePassRevTail D H K h zf qCost (J - 1) src1 dst1 cnt1 maxLhs1)
       (checkSinglePassRevTail D H K h zf qCost (J - 1) src1 dst1 cntLtJ maxLhs1))
    false


def ValidInvChain (modY : Nat) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | qCur, (q0, inv2q) :: rest =>
      q0 = qCur ∧ (2 ^ qCur * inv2q) % modY = 1 ∧ ValidInvChain modY (qCur + 1) rest


def checkQsGe2 (D H J K modX modY : Nat) (lookup : Nat → Nat)
    (src n3 umg : Nat) : Nat → List (Nat × Nat) → Bool
  | qEnd, [] =>
      Nat.ble umg ((53 - D * K) + (K + 1) * (qEnd - 1))
  | _qEnd, (q0, inv2q) :: rest =>
      let qCost := (K + 1) * (q0 - 1)
      bIf (Nat.ble umg ((53 - D * K) + qCost))
        true
        (let y := (n3 * inv2q) % modY
         let dst := lookup (y % modX)
         let okQ : Bool :=
           bIf (Nat.ble umg ((dst % 64) + qCost))
             true
             (let hs := split3Cap (y + 1) J
              let h := hs.1
              let s := hs.2
              bIf (Nat.ble J h)
                (checkHighHRev D J K qCost src dst)
                (let zf := bIf (Nat.ble h H) (s * (2 ^ h) - 1) 0
                 checkSinglePassRev D H J K h zf qCost src dst))
         okQ && checkQsGe2 D H J K modX modY lookup src n3 umg (q0 + 1) rest)


def checkOneUnitGen (D H J K modX modY inv2_1 : Nat) (invGe2 : List (Nat × Nat))
    (lookup : Nat → Nat) (x src : Nat) : Bool :=
  Nat.ble 53 (codeRev J src 1) &&
  Nat.ble (53 - D * K) (src % 64) &&
  checkAgesCap src J &&
  let n3 := 3 * x + 1
  let y1 := (n3 * inv2_1) % modY
  checkQ1Rev J src (lookup (y1 % modX)) &&
  let umg := unitMaxGainRev D K J src
  checkQsGe2 D H J K modX modY lookup src n3 umg 2 invGe2


def pot7Sub0 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae689e699) (.pair 0xd35c2986585b5d9 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6e9aa9a0719))
    (.mk (.pair 0xe35c2bbeb961759 0x35d6b9a1759559) (.pair 0xe35c34c2a9a279a 0x35ae69616d74d9) (.pair 0xbf59e37db5d33d9 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d30aa689e) (.pair 0xe35d30ae171e699 0x35ae37db5d3319) (.pair 0xbb599c5d238a199 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a18df6d9) (.pair 0xd35c2685d655459 0x35b28920718519) (.pair 0xbb59a16d74cf2d9 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a8920719) (.pair 0xd35c30c29961759 0x35ae685e696499) (.pair 0xbb59a185c5d2459 0x35e35c268637db))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae685d659) (.pair 0xe35d3099c79a599 0x35ae17db5d32d9) (.pair 0xbb59a279a592319 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70beb96175b) (.pair 0xdb5caeaa689e699 0x35baa9a37db5d9) (.pair 0xcb5aa689e692599 0x35d6b9a179a599))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8637db5d9) (.pair 0xdb5c32baa9a279a 0x35ae681c614419) (.pair 0xc75a6585748e299 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2672279a) (.pair 0xe35d30aeda6585d 0x37cefae78df6da) (.pair 0xbb599c592388119 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae1759559) (.pair 0xd35c278df6d7459 0x35ae69a279a599) (.pair 0xbb59a279a592399 0x35d6fae69e37db))
    (.mk (.pair 0xe35c2baebbebaaa 0x35d6b9a279a599) (.pair 0xe35c34c2b9a279a 0x35ae68678df6db) (.pair 0xbb59a175954e459 0x35d75ae18df6d9))
    (.mk (.pair 0xe35c2685c614419 0x36d70caeaa68a0) (.pair 0xe35d30ae69a6aaa 0x35ae78df6d7459) (.pair 0xbb599f6d7387259 0x35d76d72baa9a2))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a0718519) (.pair 0xd35c2685c6133d9 0x35ae6860716499) (.pair 0xbb59a15d238a199 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2fae8920719 0x35d6bae78df6db) (.pair 0xe35c30c34c2da65 0x37cefae78df6db) (.pair 0xc75a6196171e699 0x35e35c2b961759))
    (.mk (.pair 0xe35c2685d655459 0x36d72baa9a279a) (.pair 0xe35d309a179a599 0x35ae171c81c599) (.pair 0xbb59a175954d459 0x35d75beb9a78df))
    (.mk (.pair 0xe35c2b861759559 0x38d70aebaefaea) (.pair 0xd35c2681c612399 0x35baa99c5d33d9) (.pair 0xbf59e37db5d1359 0x35d6b9a19e37db))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b961759559) (.pair 0xd35c30aa689779b 0x35ae681c614419) (.pair 0xcb5aa689c79a599 0x35db5c32baa9a2))
    (.mk (.pair 0xe35c2671c71c81f 0x38d74c2b9a6aaa) (.pair 0xe35d30ae68df6d9 0x35ae37db5d3259) (.pair 0xbb59a1759551359 0x35d75db5caeaa6)))
  (.mk
    (.mk (.pair 0xe35c2b9a0718519 0x38d70ae8920719) (.pair 0xdb5caeaa689e699 0x35ba69aa9a1965) (.pair 0xbb59a271e696499 0x35d6b9a181c599))
    (.mk (.pair 0xe35c2bae685c6db 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae6965 0x35ae68df6d74d9) (.pair 0xc75a6585d655459 0x35d75aeb9e37db))
    (.mk (.pair 0xe35c2696179a599 0x38d70c30d30bef) (.pair 0xe35d30ae685d659 0x35ae37db5d3319) (.pair 0xbb59a1759551359 0x35d78d70ae78df))
    (.mk (.pair 0xe35c2b9aa9a1820 0x38d709a1759559) (.pair 0xd35c29961759559 0x35baa9a279a599) (.pair 0xbb59a15d2389159 0x35d6b85c7237db))
    (.mk (.pair 0xe35c2fae685d659 0x35d6b9a1759559) (.pair 0xe35c30d309a68a0 0x35ae685b5d33d9) (.pair 0xc35a21861861924 0x35e35c2baebbef))
    (.mk (.pair 0xe35c2685c81c599 0x35d70ae892071b) (.pair 0xe35d309a19616d9 0x35ae181c5d3399) (.pair 0xbb599d65544d219 0x35d75ae68678e0))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70b6996175b) (.pair 0xd35c2681c614419 0x35baa9a181c599) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a585b5d9 0x35d6b9a271e699) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xc75a6585c5d33d9 0x35e35d30ae6aaa))
    (.mk (.pair 0xe35c29961759559 0x38d74c2da6585d) (.pair 0xe35d30beb961820 0x35ae37db5d3359) (.pair 0xbb599c5d33cb1d9 0x35d75d76d72baa)))
  (.mk
    (.mk (.pair 0xe35c2b9a171c820 0x38d70ae685d659) (.pair 0xd35c278637db6db 0x35ba6aa68637db) (.pair 0xdf5beb9e37d76db 0x35d6e9a6aa6965))
    (.mk (.pair 0xe35c2bbeb9a5860 0x35d6b99c79a599) (.pair 0xe35c34c2a9a279b 0x35ae69617174d9) (.pair 0xbb59a17174cf2d9 0x35d75ae68df6d9))
    (.mk (.pair 0xe35c268619616d9 0x38d70d30beb9a5) (.pair 0xe35d30ae689e699 0x35baa9a279a599) (.pair 0xbb599d65544d259 0x35d75d6bae78df))
    (.mk (.pair 0xe35c2baa696171b 0x38d709a585e699) (.pair 0xd35c29961759559 0x35baa9a279a599) (.pair 0xbb59a1718510319 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae1718519 0x35d6b9aa9a071b) (.pair 0xd35c30c29861965 0x35ae6860716499) (.pair 0xbf59e18df6d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d30aa689e699 0x35ae17db5d3399) (.pair 0xbb599c5d2387219 0x35d75ae171c8e0))
    (.mk (.pair 0xe35c2b961759559 0x38d70beb9a1759) (.pair 0xd35c2681c612399 0x35baa9a18df6d9) (.pair 0xbb59a17174cf2d9 0x35d6b9a1718519))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b861861964) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3359) (.pair 0xc75a6585c614419 0x35d75c2ba2481c))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2a9a5860) (.pair 0xe35d30aebb69961 0x35ae689e696499) (.pair 0xbb599c614408319 0x35d75d6b9a19e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a18637db 0x38d70ae585d659) (.pair 0xd35c29961759559 0x35b26a2481e699) (.pair 0xbb59a279a592399 0x35d6fae78637db))
    (.mk (.pair 0xe35c2baefae6aaa 0x35d6b9a179a599) (.pair 0xe35c34c2baa6860 0x35ae68637db5d9) (.pair 0xbb59a1718510319 0x35d75b2891d820))
    (.mk (.pair 0xe35c2689e692599 0x35d70c2b9a1820) (.pair 0xe35d30ae8920719 0x35ae37db5d3359) (.pair 0xbb59a1759551359 0x35d78d74c2baaa))
    (.mk (.pair 0xe35c2ba2481c619 0x38d70ae78df6db) (.pair 0xd35c2685c614419 0x35ae685c79a599) (.pair 0xbb59a15d33cb1d9 0x35d6b961759559))
    (.mk (.pair 0xe35c2faea9a171b 0x35d6baa68df6d9) (.pair 0xdb5c30c30caeaa6 0x35ae689e696499) (.pair 0xc75a619616d7599 0x35e35c2b9a279a))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae19a279b) (.pair 0xe35d309a1759559 0x35ae171e696499) (.pair 0xbb599c5d23881d9 0x35d75ba69aa9a5))
    (.mk (.pair 0xe35c2b85c81c5d9 0x38d70aefae6965) (.pair 0xd35c2681c614419 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a689e699))
    (.mk (.pair 0xe35c2b9e37d86db 0x35d6b961759559) (.pair 0xd35c30a6585d659 0x35ae67db5d3299) (.pair 0xcb5aa689e696499 0x35e35c34c2faea))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b9a279a) (.pair 0xe35d30ae685e699 0x35ae37db5d3319) (.pair 0xbb59a0718510319 0x35d75d75aeb9e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a0718519 0x38d70aea9a5860) (.pair 0xd35c2ca2481c6db 0x35b669a69a6a69) (.pair 0xc35a24720716499 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bae682175b 0x35d6b9a19616d9) (.pair 0xe35c34c2b9a0860 0x35ae68df6d74d9) (.pair 0xbf59e37db5d3459 0x35d75ae6aa681c))
    (.mk (.pair 0xe35c269616114d9 0x35d70c30ae59a5) (.pair 0xe35d30ae681c6db 0x35ae37db5d3359) (.pair 0xc75a6585d655459 0x35d78d70ae78df))
    (.mk (.pair 0xe35c2b9a6a24820 0x38d709a1718519) (.pair 0xd35c2891c71c820 0x35b28920718519) (.pair 0xbb59a175954d459 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae69616d9 0x35d6ba2481c619) (.pair 0xe35c30d30aefaea 0x35ae685c614419) (.pair 0xc75a6186585b5d9 0x35e35c2fae685d))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a0719) (.pair 0xe35d309a585c6db 0x35be1ae78df6db) (.pair 0xbb59a0718510319 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70b6996175b) (.pair 0xd35c278df6d7459 0x35baa9a1718519) (.pair 0xbb59a171648e299 0x35d6b99f89e699))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b9a279e699) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xc75a6585d655459 0x35e35d30aa6965))
    (.mk (.pair 0xe35c278df6d7499 0x38d74c2baeda65) (.pair 0xe35d30beb9a175b 0x35ae37db5d3319) (.pair 0xbb599c5d33cb1d9 0x35d75d75be9ae7)))
  (.mk
    (.mk (.pair 0xe35c2b9e37d96da 0x38d70ae6861965) (.pair 0xd35c278618df6d9 0x35ba6aa685c619) (.pair 0xcb5aa689e696499 0x35d6c9a8920820))
    (.mk (.pair 0xe35c2bbeb9a8920 0x35d6b9a279a599) (.pair 0xe35c34c268df79b 0x35ae696171c820) (.pair 0xc35a2481c614419 0x35d75ae685e699))
    (.mk (.pair 0xe35c2686585c6db 0x38d70d30aea9a5) (.pair 0xe35d30ae1759559 0x35ae37db5d32d9) (.pair 0xbb59a175954d459 0x35d77d6fae78e0))
    (.mk (.pair 0xe35c2baa685c619 0x38d709a37db5d9) (.pair 0xd35c29961759559 0x35ae685c614419) (.pair 0xbb59a161440c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae185d659 0x35d6b9a6aa681c) (.pair 0xdb5c30caeaa689e 0x35ae685c79a599) (.pair 0xbf59e18df6d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2b9e37d76db 0x35d70ae68df6d9) (.pair 0xe35d30aa689e699 0x35ae17db5d3399) (.pair 0xbb59a1759551359 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70bebaa6860) (.pair 0xd35c2681c614419 0x35baa9a585c820) (.pair 0xbb59a1718510319 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b99c81c6db 0x35d6b96585b5d9) (.pair 0xd35c30aa19a279b 0x35ae685d655459) (.pair 0xc75a6585954e459 0x35d75c2b86689e))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2685d659) (.pair 0xe35d30aefae5860 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75d6e9a6aaa)))
  (.mk
    (.mk (.pair 0xe35c2b9a585b5d9 0x38d70ae586071b) (.pair 0xd35c278df6d74d9 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa681c619))
    (.mk (.pair 0xe35c2baeda65965 0x35d6b9a1759559) (.pair 0xe35c34c2b86279a 0x35ae68618637db) (.pair 0xbf59e37db5d33d9 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa68a0) (.pair 0xe35d30aea9a071b 0x35ae37db5d3359) (.pair 0xbb59a0718510319 0x35d78d70d30bef))
    (.mk (.pair 0xe35c2ba2481c619 0x38d7099c89e699) (.pair 0xd35c2b9e37db5d9 0x35ae685e696499) (.pair 0xbb59a16d74cf2d9 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae6a2481c 0x35d6baa685e699) (.pair 0xdb5c30c32baa9a2 0x35ae685c614419) (.pair 0xc75a61961759559 0x35e35c2baa6965))
    (.mk (.pair 0xe35c2685d655459 0x36d72baa9a279b) (.pair 0xe35d309a1759559 0x35ae1720716499) (.pair 0xbb599c5d2388119 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeb9a0860) (.pair 0xdb5caeaa689e699 0x35baa9a1759559) (.pair 0xdf5beb9e37d76db 0x35d6b9a37db5d9))
    (.mk (.pair 0xe35c2b9a181c599 0x35d6b8df6d74d9) (.pair 0xd35c309a0718519 0x35ae67db5d3359) (.pair 0xd35b28920717599 0x35db5c30caeaa6))
    (.mk (.pair 0xe35c277237db5d9 0x38d74c2b9a2820) (.pair 0xe35d30b69961759 0x35ae585d655459) (.pair 0xbb59a0718510319 0x35d75e35c2b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b99f6d7459 0x38d70ae69a8920) (.pair 0xd35c29961759559 0x35b269a8920719) (.pair 0xbb59a271c79a599 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bb699637db 0x35d6b9a78df6db) (.pair 0xe35c34c2bb69965 0x35ae68df6d74d9) (.pair 0xbb59a1759551459 0x35d75ae89237db))
    (.mk (.pair 0xe35c269617174d9 0x38d70c34c2bbef) (.pair 0xe35d30ae68df6d9 0x35ae37db5d3299) (.pair 0xbf59e37db5d2359 0x35d78d70beb9a5))
    (.mk (.pair 0xe35c2b9a8920719 0x38d709a179a599) (.pair 0xd35c29961759559 0x35ae685d655459) (.pair 0xbb59a16d74cf2d9 0x35d6f86b9e37db))
    (.mk (.pair 0xe35c2fae685c6db 0x35d6bae78df6db) (.pair 0xe35c30d30ae6965 0x35baa9a279a599) (.pair 0xbf59e18637db5d9 0x35e35c2da6585d))
    (.mk (.pair 0xe35c26860716499 0x36d72baaaa6860) (.pair 0xe35d309a37db5d9 0x35ae189e696499) (.pair 0xbb599c5d238a199 0x35d75ae686279a))
    (.mk (.pair 0xe35c2b961759559 0x38d70b6996175b) (.pair 0xd35c2681c612399 0x35baa9a1718519) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a18df6d9 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xc75a6585c5d33d9 0x35e35d30aebbef))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2fae6860) (.pair 0xe35d30beba2481c 0x35ae585d655459) (.pair 0xbb599c59238a199 0x35d75d75df3beb)))


def pot7Sub1 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d70ae78df6db) (.pair 0xd35c2986585e699 0x35be6ae78df6db) (.pair 0xc35a2481c592399 0x35d6e9aa9a1719))
    (.mk (.pair 0xe35c2bbeb961759 0x35d6b9a279a599) (.pair 0xe35c34c2686279b 0x35ae69616d74d9) (.pair 0xbb59a171648e299 0x35d75ae689e699))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d309a689e) (.pair 0xe35d30ae189e699 0x35ae37db5d3319) (.pair 0xbb599c5d23881d9 0x35d75d6b9e18e0))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a196171b) (.pair 0xd35c29961759559 0x35ae685d655459) (.pair 0xbb59a169648c219 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a892071b) (.pair 0xdb5c30caeaa689e 0x35ae685e696499) (.pair 0xbf59e18df6d74d9 0x35e35c268df6d9))
    (.mk (.pair 0xe35c2689e696499 0x35d70ae685d820) (.pair 0xe35d309a071e699 0x35ae17db5d3399) (.pair 0xbb59a0718510319 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70beb861759) (.pair 0xd35c2681c614419 0x35baa9a37db5d9) (.pair 0xbb59a279a592359 0x35d6b9a171e699))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8637db5d9) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35d75c2b9a37db))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2a9a279a) (.pair 0xe35d30aeda65860 0x35ae585d655459) (.pair 0xbb599c592386099 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db6db 0x38d70ae585d659) (.pair 0xd35c2b9e37d76db 0x35ae69a1759559) (.pair 0xcb5aa689e692599 0x35d6eaa6961820))
    (.mk (.pair 0xe35c2baebaebbae 0x35d6b9a1759559) (.pair 0xe35c34c2b9a279b 0x35ae686585b5d9) (.pair 0xbb59a171748e299 0x35d75ae59616d9))
    (.mk (.pair 0xe35c268df6d74d9 0x35d70c2b9668a0) (.pair 0xe35d30ae6aa681c 0x37cefae78df6db) (.pair 0xbb599f6d744d319 0x35d75d70ae59a5))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a0718519) (.pair 0xd35c2689e692599 0x35b2892279a599) (.pair 0xbb59a15d238a199 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae8920719 0x35d6baa681c619) (.pair 0xe35c30c34c2a9a2 0x35ae685d655459) (.pair 0xc75a6196181c5d9 0x35e35c2b961820))
    (.mk (.pair 0xe35c278df6d7499 0x35d70ae585d659) (.pair 0xe35d309a171c820 0x35ae171c79a599) (.pair 0xbb599c5d33cb1d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b860716499 0x38d70aebb69965) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xcb5aa689e696499 0x35d6b9a1861965))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8df6d74d9) (.pair 0xd35c309a0718519 0x35baa9a279a599) (.pair 0xcb5aa689c71e699 0x35db5c32baa9a2))
    (.mk (.pair 0xe35c2671c81c6db 0x38d74c2baa681c) (.pair 0xe35d30b6996175b 0x35ae37db5d32d9) (.pair 0xbb599e69648c219 0x35d75e35c34c2f)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae8920719) (.pair 0xd35c299617174d9 0x35ba69aa9a071b) (.pair 0xbb59a171c5d1499 0x35d6b9a179a599))
    (.mk (.pair 0xe35c2bae685c75b 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae585d 0x35ae68df6d7459) (.pair 0xcf5ae78df6d7499 0x35d75aea9a1820))
    (.mk (.pair 0xe35c2696171c820 0x36d70c30caeaaa) (.pair 0xe35d30ae685e699 0x35ae585d655459) (.pair 0xbb59a1759551359 0x35d78d70aea9a5))
    (.mk (.pair 0xe35c2b9aa9a5860 0x38d709a1759559) (.pair 0xdb5caeaa689e699 0x35ae685c5d33d9) (.pair 0xbb59a15d2389159 0x35d6b85c81c599))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d309a08a0 0x35ae685b5d33d9) (.pair 0xbf59e18618df6db 0x35e35c2bb69961))
    (.mk (.pair 0xe35c2685c79a599 0x36d72baa9a279a) (.pair 0xe35d309a18637db 0x35ae181c5d3399) (.pair 0xbb599f6d74cf2d9 0x35d75ae69a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70ae686071b) (.pair 0xd35c2681c614419 0x35baa9a179a599) (.pair 0xbb59a1718510319 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a585c820 0x35d6ca2481c5d9) (.pair 0xdb5c32baa9a279a 0x35ae67db5d32d9) (.pair 0xc75a6585c5d33d9 0x35e35d30ae68a0))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2da6585d) (.pair 0xe35d30beb85c75b 0x35ae37db5d3319) (.pair 0xbb599d65544d219 0x35d75d78d70ae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a181c6db 0x38d70ae689e81f) (.pair 0xd35c2a86689e699 0x35ba6aa68df6d9) (.pair 0xc75a6585d655459 0x35d6c9a6a2481c))
    (.mk (.pair 0xe35c2bbeb9a1759 0x35d6b9a071e699) (.pair 0xe35c34c2685d659 0x35ae69e37db5d9) (.pair 0xbb59a171648e299 0x35d75ae69e37db))
    (.mk (.pair 0xe35c268618637db 0x38d70d30aeda65) (.pair 0xe35d30ae37d86db 0x35ae37db5d3359) (.pair 0xbb599d65544d259 0x35d75d6ba248e0))
    (.mk (.pair 0xe35c2baa6861965 0x38d709a585c5d9) (.pair 0xd35c29961759559 0x35b69961759559) (.pair 0xcb5aa689e692599 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9aa9a1820) (.pair 0xd35c30c2a99f89e 0x35ae6860717499) (.pair 0xbf59e18df6d74d9 0x35e35c2685e699))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d30aa689e699 0x35ae19a279a599) (.pair 0xbb599c61440c319 0x35d75be1ae78df))
    (.mk (.pair 0xe35c2b8df6d7459 0x38d70beb9a175b) (.pair 0xd35c2681c612459 0x35baa9a19616d9) (.pair 0xbb59a171744d319 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a1759559 0x35d6b8618df6db) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35db5caeaaa9a5))
    (.mk (.pair 0xe35c2681c614419 0x38d74c269a279a) (.pair 0xe35d30aebbeb961 0x35ae585d655459) (.pair 0xbb599c592388119 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a18df6d9 0x38d70ae78df6db) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baefae685d 0x35d6b9a171c820) (.pair 0xe35c34c2ba2481c 0x35ae68678df6db) (.pair 0xc35a2481c614419 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa68a0) (.pair 0xe35d30ae892071b 0x35ae689e696499) (.pair 0xbb599f6d748c259 0x35d78d74c2bbef))
    (.mk (.pair 0xe35c2ba2482071b 0x38d709a0718519) (.pair 0xd35c29961759559 0x35ae685c71e699) (.pair 0xbb59a165544d219 0x35d6b961759559))
    (.mk (.pair 0xe35c2faea9a1965 0x35d6baa696171b) (.pair 0xdf5c30c30c33c2f 0x35ae685d655459) (.pair 0xc75a619616d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2689e692599 0x35d70ae1961820) (.pair 0xe35d30aa689e699 0x35ae171e696499) (.pair 0xbb599c5d238a199 0x35d75be6ae78e0))
    (.mk (.pair 0xe35c2b85c79a599 0x38d70aefae585d) (.pair 0xd35c2681c614419 0x35baa9a279a599) (.pair 0xbb59a1759551359 0x35d6b9a689e699))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b961759559) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xcb5aa689e696599 0x35e35c34c2a9a5))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b86279b) (.pair 0xe35d30b69961759 0x35ae37db5d3259) (.pair 0xcb5aa689e696499 0x35d75df5beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b99c614459 0x38d70aea9a0719) (.pair 0xd35c2a9a279a599 0x35ba69a6aa681c) (.pair 0xc35a24720717499 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb6996175b 0x35d6b9a18637db) (.pair 0xe35c34c2da6585d 0x35ae68df6d74d9) (.pair 0xbf59e37db5d1359 0x35d75ae6a24820))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baaaaa) (.pair 0xe35d30ae689e699 0x35ae37db5d3319) (.pair 0xcf5ae78df6d7599 0x35d78d709a78df))
    (.mk (.pair 0xe35c2b9a69a8920 0x38d709a279a599) (.pair 0xd35c2891c81c6db 0x35b28920718519) (.pair 0xbb59a15d33cb1d9 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae68637db 0x35d6ba2481c619) (.pair 0xe35c30d30b69965 0x35ae685c614419) (.pair 0xc75a6186586071b 0x35e35c2fae5860))
    (.mk (.pair 0xe35c2685c611499 0x35d70aea9a171b) (.pair 0xe35d309a585b5d9 0x35ae185d655459) (.pair 0xbb599c5d23880d9 0x35d75ae785c8e0))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70b69961759) (.pair 0xd35c2b9e37d76db 0x35baa9a1718519) (.pair 0xbb59a17174cf2d9 0x35d6b9e17637db))
    (.mk (.pair 0xe35c2b9a37db5d9 0x35d6ca2481c5d9) (.pair 0xd35c30aa672279a 0x35ae681c614419) (.pair 0xcf5ae78df6d7599 0x35e35d30aa689e))
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d74c2bb69961) (.pair 0xe35d30beb9a37db 0x35baa9a279a599) (.pair 0xbb599d65544d319 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae68df6db) (.pair 0xd35c2986196171b 0x35ba6aa685e699) (.pair 0xc35a2481c5d2459 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2bbebaa6965 0x35d6b9a279a599) (.pair 0xe35c34c26961820 0x35ae69e18df6db) (.pair 0xbf59e37db5d33d9 0x35d75ae689e699))
    (.mk (.pair 0xe35c2686585b5d9 0x38d70d30ae68a0) (.pair 0xe35d30ae585d659 0x35ae37db5d3259) (.pair 0xbb599c5d33cb1d9 0x35d75d6b9678e0))
    (.mk (.pair 0xe35c2baa685c619 0x38d709a37db5d9) (.pair 0xd35c2685c612399 0x35b28920718519) (.pair 0xbb59a161440c219 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2fae171e699 0x35d6b9a6a24820) (.pair 0xdb5c30caeaa689e 0x35ae685c71c820) (.pair 0xcf5ae19e37db5d9 0x35e35c2689e699))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae69616d9) (.pair 0xe35d309a1759559 0x35ae17db5d3399) (.pair 0xbb599e69648c219 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b89e696499 0x38d70beba2481c) (.pair 0xd35c29961759559 0x35beb9a78df6db) (.pair 0xbb59a175954d459 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b99c85d659 0x35d6b86586071b) (.pair 0xd35c30a61861965 0x35ae78df6d7459) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2689e692599 0x38d74c2685d820) (.pair 0xe35d30aefae8920 0x35ae585d655459) (.pair 0xbb599c59238a199 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585e699 0x38d70ae181c599) (.pair 0xd35c278df6d74d9 0x35be6ae78df6db) (.pair 0xbb59a1718510319 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baeda6585d 0x35d6b9a279a599) (.pair 0xe35c34c2b9a279a 0x35ae68618df6d9) (.pair 0xbb59a175954e459 0x35d75ae37db5d9))
    (.mk (.pair 0xe35c268df6d7459 0x36d70caeaa8920) (.pair 0xe35d30aea9a1820 0x35ae37db5d3359) (.pair 0xcb5aa689e696499 0x35d76d70caeaaa))
    (.mk (.pair 0xe35c2ba2481c619 0x38d7099c72071b) (.pair 0xd35c2685d655459 0x35ae686279a599) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae69a6aaa 0x35d6baa685c619) (.pair 0xdb5c30c32baa9a2 0x35ae689e696499) (.pair 0xc75a619617164d9 0x35e35c2ba2481c))
    (.mk (.pair 0xe35c2685c6133d9 0x35d70ae585d659) (.pair 0xe35d30aa689e699 0x35ae1720717499) (.pair 0xbb59a0718510319 0x35d75b2892279a))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda6585d) (.pair 0xd35c2681c614419 0x35baa9a0718519) (.pair 0xc75a6585d655459 0x35d6b9a689e699))
    (.mk (.pair 0xe35c2b9a179a599 0x35d6b9e37db5d9) (.pair 0xd35c30a6585d659 0x35ae681c614419) (.pair 0xd75b69961759559 0x35db5c30c32baa))
    (.mk (.pair 0xe35c26720716499 0x38d74c2b9a1820) (.pair 0xe35d30ae681c820 0x35ae37db5d32d9) (.pair 0xbb599c61440c219 0x35d75e35c2baaa)))
  (.mk
    (.mk (.pair 0xe35c2b9e37d76db 0x38d70ae6aa6965) (.pair 0xd35c299616d74d9 0x35b269a892071b) (.pair 0xc35a2471c71c81f 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bae68df6d9 0x35d6b9a585b5d9) (.pair 0xe35c34c2bbeb9a5 0x35ae68df6d74d9) (.pair 0xbb59a1759551359 0x35d75ae8920719))
    (.mk (.pair 0xe35c269e37db5d9 0x38d70c34c2a9a2) (.pair 0xe35d30ae696171b 0x35ae37db5d32d9) (.pair 0xbf59e37db5d1359 0x35d78d70aeda65))
    (.mk (.pair 0xe35c2b9a8920719 0x38d709a171e699) (.pair 0xd35c29961759559 0x35baa9a279a599) (.pair 0xbb59a15d238a199 0x35d6b8607174d9))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30ae689e 0x35ae685c614419) (.pair 0xbf59e18637db5d9 0x35e35c2da65860))
    (.mk (.pair 0xe35c26860717499 0x35d70ae6a2481c) (.pair 0xe35d309a37db6db 0x35ae185d655459) (.pair 0xbb599c5d238a199 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85d655459 0x38d70ae6961820) (.pair 0xd35c29961759559 0x35baa9a1718519) (.pair 0xbb59a17174cf2d9 0x35d6b9a0718519))
    (.mk (.pair 0xe35c2b9a19616d9 0x35d6b9617174d9) (.pair 0xdb5c32baa9a279a 0x35baa9a279a599) (.pair 0xc75a6585c5d33d9 0x35e35d30b69961))
    (.mk (.pair 0xe35c2a9a279a599 0x38d74c2fae585d) (.pair 0xe35d30beb9aa9a5 0x35ae37db5d32d9) (.pair 0xbb599c61440c219 0x35d75d75e35c2f)))


def pot7Sub2 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a1718519 0x38d70ae686071b) (.pair 0xd35c2a86689e699 0x35ba6aa681c619) (.pair 0xc35a2481c592459 0x35d6e9aa9a37db))
    (.mk (.pair 0xe35c2bbeb961820 0x35d6b9a1759559) (.pair 0xe35c34c2a9a279a 0x35ae69616d74d9) (.pair 0xbf59e37db5d33d9 0x35d75ae685d820))
    (.mk (.pair 0xe35c268637db6db 0x38d70d30aa689e) (.pair 0xe35d30ae189e699 0x35ae585d655459) (.pair 0xbb599d65544d259 0x35d75d6b9a78e0))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a1861965) (.pair 0xdb5caeaa689e699 0x35ae685b5d33d9) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a8920719) (.pair 0xd35c30c29961759 0x35ae685e696499) (.pair 0xbf59e18df6d7599 0x35e35c269e37db))
    (.mk (.pair 0xe35c2685c612459 0x35d70ae78df6db) (.pair 0xe35d3099c89e699 0x35ae17db5d3319) (.pair 0xcb5aa689e696499 0x35d75ae37db5d9))
    (.mk (.pair 0xe35c2b85c614419 0x38d70beb961759) (.pair 0xd35c2681c614419 0x35baa9a37db5d9) (.pair 0xbb59a1718510319 0x35d6b9a189e699))
    (.mk (.pair 0xe35c2b9a0718599 0x35d6b8637db5d9) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2a9a279a) (.pair 0xe35d30aeda65860 0x35ae78df6d7499) (.pair 0xbb59a0718510319 0x35d75d6f86b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae689e699) (.pair 0xd35c2685d655459 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa6865860))
    (.mk (.pair 0xe35c2baebb69961 0x35d6b9e37db5d9) (.pair 0xe35c34c2b9a1965 0x35ae686585e699) (.pair 0xbf59e37db5d33d9 0x35d75ae58637db))
    (.mk (.pair 0xe35c2685c6124d9 0x36d70caeaa689e) (.pair 0xe35d30ae6a24820 0x35ae585d655459) (.pair 0xbb599f6d744d259 0x35d76d72baaaaa))
    (.mk (.pair 0xe35c2ba2481c6db 0x38d709a0718519) (.pair 0xd35c2685c614419 0x35ae6861759559) (.pair 0xbb59a16d74cf2d9 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae8920719 0x35d6baa681c619) (.pair 0xe35c30c34c2baaa 0x35ae78df6d7499) (.pair 0xc75a6196179a599 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2b9e37db5d9 0x36d72baa9a279a) (.pair 0xe35d309a181c6db 0x35ae171c71c81f) (.pair 0xbb599d65544d1d9 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b860717499 0x38d70aebbeb9a5) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbf59e37db5d2459 0x35d6b9a19e37db))
    (.mk (.pair 0xe35c2b9a1718519 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae681c614419) (.pair 0xd35b2891c81c5d9 0x35db5c32baa9a5))
    (.mk (.pair 0xe35c2681c79a599 0x38d74c2ba24820) (.pair 0xe35d30b69961965 0x35ae37db5d31d9) (.pair 0xbb599e69648d219 0x35d75e35d30bef)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae8920820) (.pair 0xdb5caeaa689e699 0x35ba69aa9a1820) (.pair 0xbb59a271e696499 0x35d6ca2481c820))
    (.mk (.pair 0xe35c2bae685e699 0x35d6b9a78df6db) (.pair 0xe35c34c2faea9a5 0x35be6ae78df6db) (.pair 0xdf5beb9e37db5d9 0x35d75aea9a5860))
    (.mk (.pair 0xe35c2696181c6db 0x37d70c30c30cf3) (.pair 0xe35d30ae689e699 0x35ae37db5d32d9) (.pair 0xbb59a1759551359 0x35d78d70ae78e0))
    (.mk (.pair 0xe35c2b9aa9a0719 0x38d709a279a599) (.pair 0xd35c28920716499 0x35ae685c5d33d9) (.pair 0xbb59a15d2389159 0x35d6b85c79a599))
    (.mk (.pair 0xe35c2fae681c6db 0x35d6ba2481c619) (.pair 0xe35c30d30aa689e 0x35ae685b5d32d9) (.pair 0xc75a61861961820 0x35e35c2bbeb961))
    (.mk (.pair 0xe35c2685c71c820 0x35d70ae8920719) (.pair 0xe35d309a18df6d9 0x35ae185d655459) (.pair 0xbb599c5d33cb1d9 0x35d75ae69a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70b69961759) (.pair 0xd35c2681c614419 0x35baa9a171c820) (.pair 0xbb59a171648e299 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2da6585d6db 0x35d6b9a279a599) (.pair 0xdb5c32baa9a279a 0x35ae67db5d32d9) (.pair 0xc75a6585c5d33d9 0x35e35d30ae58a0))
    (.mk (.pair 0xe35c278df6d7459 0x38d74c2da6585d) (.pair 0xe35d30beb85b75b 0x35ae481c614419) (.pair 0xbb599f6d74cf2d9 0x35d75d77d6fae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a179a599 0x38d70ae78df6db) (.pair 0xd35c278637db5d9 0x35ba6aa696171b) (.pair 0xcf5ae78df6d7499 0x35d6e9a69aa9a5))
    (.mk (.pair 0xe35c2bbeb9a175b 0x35d6b9a181c5d9) (.pair 0xe35c34c2672279a 0x35ae69617174d9) (.pair 0xbf59e37db5d33d9 0x35d75ae6861965))
    (.mk (.pair 0xe35c268618df6d9 0x38d70d30b69961) (.pair 0xe35d30ae1718519 0x35ae37db5d3319) (.pair 0xbb599c614408319 0x35d75d6b9a8920))
    (.mk (.pair 0xe35c2baa68df6db 0x38d709a585b5d9) (.pair 0xdb5caeaa689e699 0x35b28920718519) (.pair 0xbb59a279a592359 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9ea9a5860) (.pair 0xd35c30c2a9a18a0 0x35ae78637db5d9) (.pair 0xbf59e18df6d74d9 0x35e35c2689e699))
    (.mk (.pair 0xe35c2685c612459 0x35d70ae686279b) (.pair 0xe35d309a0718519 0x35ae17db5d3399) (.pair 0xbb599c61440c219 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b9e37d76db 0x38d70beb9a1965) (.pair 0xd35c2681c612399 0x35baa9a18637db) (.pair 0xbb59a175954f459 0x35d6b9a1718519))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b861961820) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35db5caeaa68a0))
    (.mk (.pair 0xe35c2681c614419 0x38d74c269a279a) (.pair 0xe35d30aebaefaea 0x35ae37db5d3359) (.pair 0xbb599c59238a199 0x35d75d6fae19e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a196171b 0x38d70ae689e699) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa685c619))
    (.mk (.pair 0xe35c2baefae5860 0x35d6b9e18df6db) (.pair 0xe35c34c2b9a6aaa 0x35ae68637db5d9) (.pair 0xbb59a279a592319 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268df6d74d9 0x35d70c2b9a18a0) (.pair 0xe35d30ae8920719 0x35ae585d655459) (.pair 0xbb599f6d748d259 0x35d78d74c2a9a2))
    (.mk (.pair 0xe35c2b9a181c599 0x38d70ae78df6db) (.pair 0xd35c2685c612399 0x35b2892081c5d9) (.pair 0xbb59a16d74cf2d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2faea9a071b 0x35d6baa6861965) (.pair 0xe35c30c30d30bef 0x35ae685d655459) (.pair 0xc75a619616d74d9 0x35e35c2b9a37db))
    (.mk (.pair 0xe35c2a9a279a599 0x35d70ae1865860) (.pair 0xe35d309a1759559 0x35ae171e696499) (.pair 0xbb599c61440c219 0x35d75be6ae78df))
    (.mk (.pair 0xe35c2b85c72071b 0x38d70aefaea9a5) (.pair 0xd35c29961759559 0x35baa9a0718519) (.pair 0xbb59a1759551459 0x35d6b9a78637db))
    (.mk (.pair 0xe35c2b9a1718519 0x35d6b8df6d74d9) (.pair 0xd35c309a0718519 0x35ae67db5d3299) (.pair 0xcb5aa689e696499 0x35e35c34c2b9a5))
    (.mk (.pair 0xe35c2671e696599 0x38d74c2b9a279a) (.pair 0xe35d30b69961759 0x35ae37db5d3259) (.pair 0xbb59a279a592459 0x35d75d75ae59e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a0718519 0x38d70aea9a1719) (.pair 0xd35c2a9a271e699 0x35b269a6a24820) (.pair 0xcf5ae77237db5d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a18df6d9) (.pair 0xe35c34c2da6585d 0x35ae689e696499) (.pair 0xcb5aa689e692599 0x35d75ae69a8920))
    (.mk (.pair 0xe35c269616124d9 0x36d70c32baa9a2) (.pair 0xe35d30ae685d659 0x35ae481c614419) (.pair 0xd75b69961759559 0x35d78d70aa689e))
    (.mk (.pair 0xe35c2b9a6aa6965 0x38d709a1759559) (.pair 0xd35c2689c79a599 0x35b28920718519) (.pair 0xbb59a165544d1d9 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae68df6d9 0x35d6ba2482071b) (.pair 0xe35c30d30beb9a5 0x35ae685d655459) (.pair 0xc75a6186585c5d9 0x35e35c2fae8920))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a1965) (.pair 0xe35d309a585e699 0x35ae18df6d7499) (.pair 0xbb599c614408319 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b85c614419 0x38d70ae6721759) (.pair 0xd35c2685d655459 0x35baa9a1718519) (.pair 0xbb59a171238a1d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a37db5d9 0x35d6b9a279a599) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3319) (.pair 0xd75b69961759559 0x35e35d309a18a0))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2bbebaaa) (.pair 0xe35d30beb9a1759 0x35ae37db5d3359) (.pair 0xbb59a1759551359 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1718519 0x38d70ae6961820) (.pair 0xd35c29861861964 0x35ba6aa685c619) (.pair 0xc35a2481c5d2399 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2bbeba2481c 0x35d6b99e696499) (.pair 0xe35c34c2a9a5860 0x35ae696179a599) (.pair 0xbf59e37db5d33d9 0x35d75ae689e699))
    (.mk (.pair 0xe35c2686585e699 0x38d70d30ae689e) (.pair 0xe35d30ae585d659 0x35ae37db5d3319) (.pair 0xbb599d65544d1d9 0x35d75d6b9a279a))
    (.mk (.pair 0xe35c2baa686071b 0x38d709a37db5d9) (.pair 0xd35c2685c6133d9 0x35ae685b5d33d9) (.pair 0xbb59a161440c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae185d659 0x35d6b9a69a8920) (.pair 0xd35c30c29961759 0x35ae785c8df6db) (.pair 0xbb59a185d655459 0x35e35c2681d820))
    (.mk (.pair 0xe35c278df6d7499 0x35d70ae68637db) (.pair 0xe35d309e37d96db 0x35ae17db5d3399) (.pair 0xbb599e69648d219 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b961759559 0x38d70beb9a6aaa) (.pair 0xd35c2681c612399 0x35baa9a585b5d9) (.pair 0xbb59a171748e299 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a071e699 0x35d6b86585c5d9) (.pair 0xd35c309e18df79b 0x37cefae78df6db) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2a9a279b) (.pair 0xe35d30aefae6965 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75d6fae49e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585c5d9 0x38d70ae17db5d9) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a279a592459 0x35d6eaa681c619))
    (.mk (.pair 0xe35c2baeda65860 0x35d6b9a1759559) (.pair 0xe35c34c2b9a279a 0x35ae686196171b) (.pair 0xbb59a171748e299 0x35df5beb9e37db))
    (.mk (.pair 0xe35c269e37d76db 0x35d70c2baa6965) (.pair 0xe35d30aea9a5860 0x35ae585d655459) (.pair 0xbb59a279a592459 0x35d78d70c30d34))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a081c599) (.pair 0xd35c278df6d7599 0x35ae685e696499) (.pair 0xbb59a15d238a199 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae6aa681c 0x35d6baa685c619) (.pair 0xd35c30c30aa19a5 0x35ae685d655459) (.pair 0xc75a619617174d9 0x35e35c2b9aa9a5))
    (.mk (.pair 0xe35c2685c611359 0x35d70ae689e699) (.pair 0xe35d309a1718519 0x35ae17637db5d9) (.pair 0xbb599c5d23881d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda6585d) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xcf5ae78df6d7499 0x35d6b9a37db5d9))
    (.mk (.pair 0xe35c2b9a279c820 0x35d6b961759559) (.pair 0xd35c309a0718519 0x35ae685d655459) (.pair 0xd35b28920716499 0x35e35c30d30aa6))
    (.mk (.pair 0xe35c2672279a599 0x38d74c2b9a5860) (.pair 0xe35d30b6996175b 0x35ae37db5d3259) (.pair 0xbb599c61440c319 0x35d75e35c2bbef)))
  (.mk
    (.mk (.pair 0xe35c2b99d655459 0x38d70ae6a2481c) (.pair 0xdb5caeaa689e699 0x35b269a8920719) (.pair 0xc35a2471c81c6db 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bb6996175b 0x35d6b9a585e699) (.pair 0xe35c34c2baeda65 0x35ae68df6d74d9) (.pair 0xbb59a1759551359 0x35d75ae8920719))
    (.mk (.pair 0xe35c269617174d9 0x38d70c34c2b9a2) (.pair 0xe35d30ae6861965 0x35ae37db5d3219) (.pair 0xc35a2481c614419 0x35d78d70b69961))
    (.mk (.pair 0xe35c2b9a8920820 0x38d709a181c5d9) (.pair 0xd35c2689e696499 0x35b69961759559) (.pair 0xbb59a16d74cf2d9 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae685e699 0x35d6ba2481c619) (.pair 0xe35c30d30aea9a5 0x35ae685b5d3359) (.pair 0xbf59e18637db5d9 0x35e35c2da65860))
    (.mk (.pair 0xe35c278637db5d9 0x36d72baa9a6aaa) (.pair 0xe35d309a689e699 0x35ae181c5d3399) (.pair 0xbb599c5d23870d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b8df6d7459 0x38d70b69965860) (.pair 0xd35c29961759559 0x35beb9e37db5d9) (.pair 0xbb59a17133cb1d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a18637db 0x35d6b9617174d9) (.pair 0xd35c309a1718519 0x35ae67db5d3359) (.pair 0xc75a6585c614419 0x35e35d30beb961))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2fae6aaa) (.pair 0xe35d30bebaa6860 0x35ae37db5d3259) (.pair 0xbb599c59238a199 0x35d75d75d78d74)))


def pot7Sub3 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a279a599 0x38d70ae689e699) (.pair 0xd35c2a86689e699 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6e9aa9a0719))
    (.mk (.pair 0xe35c2bbeb85c75b 0x37d6fae78df6db) (.pair 0xe35c34c2685d659 0x35ae69616d74d9) (.pair 0xbf59e37db5d33d9 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268617165d9 0x38d70d30aa689e) (.pair 0xe35d30ae586071b 0x35ae37db5d32d9) (.pair 0xbb599c61440c219 0x35d75d6b9e18e0))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a18df6db) (.pair 0xd35c2689e696499 0x35ae685b5d33d9) (.pair 0xbb59a175954d459 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae37d86db 0x35d6b9a8920719) (.pair 0xdb5c30caeaa689e 0x35ae685e696499) (.pair 0xbf59e18df6d74d9 0x35e35c26861965))
    (.mk (.pair 0xe35c2685c614459 0x36d72baa9a279b) (.pair 0xe35d3099c89e699 0x35ae185d655459) (.pair 0xbb59a279a592459 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70beb961759) (.pair 0xd35c2681c614419 0x35beb9a78df6db) (.pair 0xc35a2481c614419 0x35d6fae19e37db))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8637db5d9) (.pair 0xdb5c32baa9a279b 0x35ae689e696499) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2682279b) (.pair 0xe35d30aeb9a0860 0x35beb9e37db5d9) (.pair 0xbb599c5923881d9 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae279a599) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a1718510319 0x35d6eaa68df6d9))
    (.mk (.pair 0xe35c2baebbeb961 0x35d6b9a1759559) (.pair 0xe35c34c2b9a079b 0x35ae686585c5d9) (.pair 0xbb59a1759551359 0x35d75ae19e37db))
    (.mk (.pair 0xe35c2689e696499 0x36d70caeaa68a0) (.pair 0xe35d30ae69a8920 0x35ae78df6d7499) (.pair 0xbb599f6d744d259 0x35d76d72baa9a2))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a0718499) (.pair 0xd35c29961759559 0x35ae6860716499) (.pair 0xbb59a15d2389159 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae892071b 0x35d6baa681c619) (.pair 0xe35c30c34c2bbef 0x35beb9e37db5d9) (.pair 0xc75a6196172071b 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae585d659) (.pair 0xe35d309a179a599 0x35ae171c8df6db) (.pair 0xbb59a1759551359 0x35d75baa9a1965))
    (.mk (.pair 0xe35c2b8637d76db 0x38d70aebaeda65) (.pair 0xd35c2681c614419 0x35baa9a0718519) (.pair 0xbf59e37db5d1359 0x35d6b9a1961820))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8df6d74d9) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3319) (.pair 0xcb5aa689c79a599 0x35db5c32baa9a2))
    (.mk (.pair 0xe35c2681c71e699 0x38d74c2b9a8920) (.pair 0xe35d30b6996175b 0x35ae37db5d3319) (.pair 0xbb599f6d74cf2d9 0x35d75db5caeaaa)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae892071b) (.pair 0xd35c29961759559 0x35ba69aa9a5860) (.pair 0xbb59a271e696499 0x35d6fae19e37db))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae6860 0x35ae685d655459) (.pair 0xc75a6585d655459 0x35d75aea9a0719))
    (.mk (.pair 0xe35c2696179a599 0x38d70c30d30aea) (.pair 0xe35d30ae689e6db 0x35ae37db5d3219) (.pair 0xbb59a1759551359 0x35d78d70ae78df))
    (.mk (.pair 0xe35c2b9aa9a1719 0x38d70ae78df6db) (.pair 0xdb5caeaa689e699 0x35ae685c614419) (.pair 0xbb59a16d74cf2d9 0x35d6b85c71c820))
    (.mk (.pair 0xe35c2fae685d659 0x35d6bae78df6db) (.pair 0xe35c30d309a689e 0x35ae685c614419) (.pair 0xc75a61861865860 0x35e35c2baefaea))
    (.mk (.pair 0xe35c2685d81c6db 0x35d70ae8920719) (.pair 0xe35d309a196171b 0x35ae181c5d3399) (.pair 0xbb59a0718510319 0x35d75ae68678df))
    (.mk (.pair 0xe35c2b961759559 0x38d70b69961759) (.pair 0xd35c29961759559 0x35beb9e18df6db) (.pair 0xbb59a171648e299 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a585b5d9 0x35d6ca2472071b) (.pair 0xd35c30a6585d659 0x35ae67db5d3259) (.pair 0xc75a6585c5d33d9 0x35e35d30ae8920))
    (.mk (.pair 0xe35c2b9e37d76db 0x38d74c2da65965) (.pair 0xe35d30beb861759 0x35ae585d655459) (.pair 0xbb599c5d33cb1d9 0x35d75d78d74c2f)))
  (.mk
    (.mk (.pair 0xe35c2b9a171e699 0x38d70ae689e699) (.pair 0xd35c2a86689e699 0x35ba6aa6861965) (.pair 0xdf5beb9e37db5d9 0x35d6e9a6aa6860))
    (.mk (.pair 0xe35c2bbeb9a37db 0x35d6b99d79a599) (.pair 0xe35c34c2a9a279a 0x35ae69a279a599) (.pair 0xbf59e37db5d3459 0x35d75ae69e37db))
    (.mk (.pair 0xe35c2686196171b 0x38d70d30bebaaa) (.pair 0xe35d30ae585d659 0x35ae481c614419) (.pair 0xbb599d65544d259 0x35d75d6baa6965))
    (.mk (.pair 0xe35c2baa6961820 0x38d709a586071b) (.pair 0xd35c2685c614419 0x35b28920718519) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9aa9a0719) (.pair 0xd35c30c2a8668a0 0x35ae6860716499) (.pair 0xbf59e18df6d74d9 0x35e35c2a9a279a))
    (.mk (.pair 0xe35c2685c612399 0x35d70ae78df6db) (.pair 0xe35d309a0718519 0x35ae17db5d3319) (.pair 0xbb599c61440c219 0x35d75ae172279a))
    (.mk (.pair 0xe35c2b85d655459 0x38d70beb9a175b) (.pair 0xd35c2681c612399 0x35baa9a18df6d9) (.pair 0xbb59a171748e299 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b861865860) (.pair 0xd35c309e37db5d9 0x35ae67db5d3359) (.pair 0xcb5aa689e696499 0x35d75c2ba2481c))
    (.mk (.pair 0xe35c2681c612459 0x38d74c268637db) (.pair 0xe35d30aebb69965 0x35baa9a279a599) (.pair 0xbb599c59238a199 0x35d75d6f9ab9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a1861965 0x38d70ae1759559) (.pair 0xd35c278df6d74d9 0x35b26a2482071b) (.pair 0xbb59a279a592399 0x35d6eaa685c820))
    (.mk (.pair 0xe35c2baefae8920 0x35d6b9a179a599) (.pair 0xe35c34c2baa681c 0x35ae68637db5d9) (.pair 0xbb59a1718510319 0x35d75ae689e699))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae8920719 0x35ae37db5d3359) (.pair 0xbb599f6d74cf2d9 0x35d78d74c2b9a2))
    (.mk (.pair 0xe35c2b9a179a599 0x38d709e37db5d9) (.pair 0xd35c2685c6133d9 0x35ae685c79a599) (.pair 0xbb59a15d33cb1d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2faea9a1820 0x35d6baa68df6db) (.pair 0xdb5c30c30caeaa6 0x35baa9a279a599) (.pair 0xc75a619616d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2685c612359 0x35d70ae19a279a) (.pair 0xe35d309a1759559 0x35ae171e696499) (.pair 0xbb599c5d238a199 0x35d75ba69a6aaa))
    (.mk (.pair 0xe35c2b85c81c599 0x38d70aefae6860) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a585c5d9))
    (.mk (.pair 0xe35c2b9e37db5d9 0x37d6fae78df6db) (.pair 0xdb5c32baa9a279a 0x35ae67db5d32d9) (.pair 0xcb5aa689e696499 0x35e35c34c2da65))
    (.mk (.pair 0xe35c2672279a599 0x38d74c2b961759) (.pair 0xe35d30ae686071b 0x35ae37db5d32d9) (.pair 0xbb59a0718510319 0x35d75df5bebaaa)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70aea9a37db) (.pair 0xdb5caeaa689e699 0x35b269a69a8920) (.pair 0xc35a24720716499 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bae681c820 0x35d6b9a196171b) (.pair 0xe35c34c2da6585d 0x35ae685d655459) (.pair 0xbf59e37db5d2359 0x35df5bebaa6965))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baa9a2) (.pair 0xe35d30ae689e699 0x35ae37db5d3319) (.pair 0xc75a6585d655459 0x35d78d70ae78df))
    (.mk (.pair 0xe35c2b9a6a2481c 0x38d709a1759559) (.pair 0xd35c2689c71e699 0x35baa9a279a599) (.pair 0xbb59a1759551359 0x35d6f86b9e37db))
    (.mk (.pair 0xe35c2fae696171b 0x35d6b9a181c599) (.pair 0xe35c30d30aeda65 0x35ae685b5d3299) (.pair 0xc75a6186585b5d9 0x35e35c2fae6965))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a071b) (.pair 0xe35d309a689e699 0x35ae19e37db5d9) (.pair 0xbb599c5d238a199 0x35d75ae685d659))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70b69961759) (.pair 0xd35c29961759559 0x35baa9a1718519) (.pair 0xbb59a17174cf2d9 0x35d6b99f79a599))
    (.mk (.pair 0xe35c2b9a37db6db 0x35d6ca2472071b) (.pair 0xdb5c32baa9a279a 0x35ae685d655459) (.pair 0xc75a6585d655459 0x35e35d309a68a0))
    (.mk (.pair 0xe35c2a9a279a599 0x38d74c2baebbef) (.pair 0xe35d30beb9a175b 0x35ae37db5d3319) (.pair 0xbb599c5d33cb1d9 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d70ae6865860) (.pair 0xd35c278618df6db 0x35ba6aa685c619) (.pair 0xcb5aa689e692599 0x35d6c9a8920719))
    (.mk (.pair 0xe35c2bbeb9aa9a5 0x35d6b9a0718519) (.pair 0xe35c34c269a279a 0x35ae696171e699) (.pair 0xcb5aa689e696499 0x35d75ae78637db))
    (.mk (.pair 0xe35c2686585c5d9 0x38d70d30ae6aaa) (.pair 0xe35d30ae37d86db 0x35ae585d655459) (.pair 0xbb59a1759551359 0x35d77d6fae78e0))
    (.mk (.pair 0xe35c2baa685c619 0x38d709a37db5d9) (.pair 0xd35c2685c614419 0x35ae689e696499) (.pair 0xbb59a161440c219 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae185d659 0x35d6b9a6aa6965) (.pair 0xdb5c30caeaa689e 0x35ae685c79a599) (.pair 0xbf59e18df6d7599 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2b9e37db5d9 0x35d70ae68df6d9) (.pair 0xe35d309a0718519 0x35ae17db5d3399) (.pair 0xbb599f6d74cf2d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b961759559 0x38d70bebaa681c) (.pair 0xd35c2681c612399 0x35baa9a585e699) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b99c85d659 0x35d6b86585b5d9) (.pair 0xd35c30a61961820 0x35ae685d655459) (.pair 0xc75a6585b5d33d9 0x35d75c2b961965))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2a9a279b) (.pair 0xe35d30aefae585d 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75d6f9ab9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585b5d9 0x38d70ae171c820) (.pair 0xd35c278df6d74d9 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa681c619))
    (.mk (.pair 0xe35c2baeda65860 0x35d6b9a1718519) (.pair 0xe35c34c2b86279b 0x35ae6861861964) (.pair 0xbb59a171748e319 0x35d75ae689e699))
    (.mk (.pair 0xe35c2685d655459 0x35d70c2ba2481c) (.pair 0xe35d30aea9a0719 0x35ae37db5d3359) (.pair 0xbb59a0718510319 0x35d78d70d30aea))
    (.mk (.pair 0xe35c2ba2481c619 0x38d7099c79a599) (.pair 0xd35c29961759559 0x35ae685e696499) (.pair 0xbb59a15d238a199 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae6a24820 0x35d6baa686071b) (.pair 0xd35c30c30aa09a2 0x35ae685c5d33d9) (.pair 0xcf5ae19e37d76db 0x35e35c2baa6860))
    (.mk (.pair 0xe35c2685c614419 0x35d70b2891d820) (.pair 0xe35d30aa689e699 0x35ae1720716499) (.pair 0xbb599c5d2389159 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda6585d) (.pair 0xd35c2681c614419 0x37cefae78df6db) (.pair 0xdf5beb9e37db5d9 0x35d6b9a689e699))
    (.mk (.pair 0xe35c2b9a181c6db 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xd35b28920717499 0x35db5c30caeaa6))
    (.mk (.pair 0xe35c26721759559 0x38d74c2b9a279a) (.pair 0xe35d30b69961759 0x35ae37db5d3359) (.pair 0xbb599c61440c219 0x35d75e35c2b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae69aa9a5) (.pair 0xd35c299616d74d9 0x35b269a8920719) (.pair 0xbb59a271c79a599 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb69961965 0x35d6b9a585c5d9) (.pair 0xe35c34c2bb69961 0x35ae68df6d74d9) (.pair 0xbb59a1759551359 0x35d75ae8920820))
    (.mk (.pair 0xe35c26961717599 0x38d70c34c2faea) (.pair 0xe35d30ae68df6db 0x35ae37db5d32d9) (.pair 0xbf59e37db5d2359 0x35d78d70bebaaa))
    (.mk (.pair 0xe35c2b9a892071b 0x38d709a179a599) (.pair 0xdb5caeaa689e699 0x35ae685d655459) (.pair 0xbb59a15d238a199 0x35d6b86689e699))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30ae68a0 0x35ae685c614419) (.pair 0xbf59e18637db5d9 0x35e35c2b9a0860))
    (.mk (.pair 0xe35c26860716499 0x35d70ae6aa681c) (.pair 0xe35d309a37db5d9 0x35ae19a279a599) (.pair 0xbb599c5d238a199 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b9e37d76db 0x38d70ae68df6d9) (.pair 0xd35c2681c614419 0x35baa9a1718519) (.pair 0xbb59a1718510319 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a18df6d9 0x37d6fae78df6db) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3319) (.pair 0xc75a6585c5d33d9 0x35e35d30aefaea))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2fae685d) (.pair 0xe35d30beba2481c 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75d75df3beb)))


def pot7Sub4 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a1759599 0x38d70ae685d659) (.pair 0xd35c2986586071b 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2bbeb85b75b 0x35d6b9a0717499) (.pair 0xe35c34c2685d820 0x35ae69a279a599) (.pair 0xbb59a171648e299 0x35d75ae681c619))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d30aa6965) (.pair 0xe35d30ae181c599 0x35ae37db5d32d9) (.pair 0xbb599d65544d259 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa681c619 0x38d70aa6961820) (.pair 0xdb5caeaa689e699 0x35b28920718519) (.pair 0xbb59a169648c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae1718519 0x35d6b9a8920820) (.pair 0xdb5c30caeaa689e 0x35ae685e696499) (.pair 0xbf59e18df6d74d9 0x35e35c269e37db))
    (.mk (.pair 0xe35c2689e692599 0x35d70ae685e699) (.pair 0xe35d3099c72071b 0x35ae17db5d3399) (.pair 0xbb59a0718510319 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b961759559 0x38d70beb86175b) (.pair 0xd35c2681c612399 0x35baa9a37db5d9) (.pair 0xbb59a279a592319 0x35d6b9e17237db))
    (.mk (.pair 0xe35c2b9a0718519 0x35d6b8637db5d9) (.pair 0xd35c30a6585d659 0x35ae685d655459) (.pair 0xc75a6585b5d33d9 0x35db5caeaa6965))
    (.mk (.pair 0xe35c2681c611359 0x38d74c2a9a279b) (.pair 0xe35d30aeda6585d 0x35ae585d655459) (.pair 0xbb599c5923881d9 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae689e699) (.pair 0xdb5caeaa689e699 0x35be6ae78df6db) (.pair 0xc35a2481c614419 0x35d6eaa69616d9))
    (.mk (.pair 0xe35c2baebaefaea 0x35d6b9a279a599) (.pair 0xe35c34c2b9a1820 0x35ae686585b5d9) (.pair 0xbf59e37db5d33d9 0x35d75ae19e37db))
    (.mk (.pair 0xe35c2685c612459 0x35d70c2b86689e) (.pair 0xe35d30ae6aa6965 0x35beb9e37db5d9) (.pair 0xbb599f6d744d259 0x35d76d72baa9a2))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a1759559) (.pair 0xd35c2685c614419 0x35ae6860717499) (.pair 0xbb59a16d74cf2d9 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae8920719 0x35d6baa681c619) (.pair 0xe35c30c34c2a9a2 0x35ae685d655459) (.pair 0xc75a6196181c599 0x35e35c2b8637db))
    (.mk (.pair 0xe35c2a9a279a599 0x35d70ae78df6db) (.pair 0xe35d309a171e699 0x35ae171c79a599) (.pair 0xbb599c5d33cb1d9 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b860716499 0x38d70aebb69961) (.pair 0xd35c29961759559 0x35baa9a0718519) (.pair 0xcb5aa689e692599 0x35d6b9a1865860))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8df6d74d9) (.pair 0xd35c30a6585d659 0x35ae681c614419) (.pair 0xd35b2891c72071b 0x35db5c32baa9a5))
    (.mk (.pair 0xe35c2671c81c5d9 0x38d74c2baa6965) (.pair 0xe35d30ae6961820 0x35ae585d655459) (.pair 0xbb599e69648c219 0x35d75e35c30d34)))
  (.mk
    (.mk (.pair 0xe35c2b9a0718519 0x38d70ae892071b) (.pair 0xd35c29961759559 0x35ba69aa9a0719) (.pair 0xbb59a271e696499 0x35d6b9a179a599))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae585d 0x35ae68df6d74d9) (.pair 0xcf5ae78df6d7599 0x35d75aea9a1719))
    (.mk (.pair 0xe35c2696171e699 0x36d70c30caeaa6) (.pair 0xe35d30ae686071b 0x35ae37db5d3359) (.pair 0xbb59a1759551359 0x35d78d70ae6aaa))
    (.mk (.pair 0xe35c2b9aa9a37db 0x38d709a17184d9) (.pair 0xd35c29961759559 0x35b28920718519) (.pair 0xbb59a15d33cb1d9 0x35d6b9619e37db))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30aa689e 0x35ae685d655459) (.pair 0xbf59e18618df6d9 0x35e35c2bb69965))
    (.mk (.pair 0xe35c2685c79a599 0x35d70ae892071b) (.pair 0xe35d309a1861965 0x35ae181c5d3399) (.pair 0xbb59a175954d459 0x35d75ae69a279a))
    (.mk (.pair 0xe35c2b89e696499 0x38d70b69961820) (.pair 0xd35c2681c612459 0x35baa9a179a599) (.pair 0xbb59a171238a199 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a585e699 0x37d6fae78df6db) (.pair 0xd35c30a6585d659 0x35ae681c614419) (.pair 0xc75a6585c5d33d9 0x35e35d30ae6965))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2da6585d) (.pair 0xe35d30beb961759 0x35ae37db5d3319) (.pair 0xbb599d65544d319 0x35d75d78d70bef)))
  (.mk
    (.mk (.pair 0xe35c2b9a181c5d9 0x38d70ae685e699) (.pair 0xd35c278637db5d9 0x35ba6aa68df6db) (.pair 0xc75a6585d655459 0x35d6c9a6a2481c))
    (.mk (.pair 0xe35c2bbeb9a1759 0x35d6b9a176071b) (.pair 0xe35c34c2a9a279a 0x35ae6961759559) (.pair 0xbf59e37db5d33d9 0x35d75ae6961820))
    (.mk (.pair 0xe35c26861861964 0x38d70d30aebbef) (.pair 0xe35d30ae689e699 0x35ae37db5d3319) (.pair 0xbb599d65544d259 0x35d75d6bae78df))
    (.mk (.pair 0xe35c2baa6865860 0x38d709a585c5d9) (.pair 0xd35c2685c614419 0x37cefae78df6db) (.pair 0xc35a2481c614419 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9aa9a1719) (.pair 0xdb5c30caeaa689e 0x35ae686279a599) (.pair 0xbf59e18df6d74d9 0x35e35c278637db))
    (.mk (.pair 0xe35c2689e696499 0x35d70ae685d659) (.pair 0xe35d309a1759559 0x35ae181c614419) (.pair 0xbb599c61440c219 0x35d75ae19a279a))
    (.mk (.pair 0xe35c2b961759559 0x38d70beb9a1820) (.pair 0xd35c2681c612399 0x35baa9a196171b) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2da6585d6db 0x35d6b9618df6d9) (.pair 0xdb5c32baa9a279a 0x35ae685d655459) (.pair 0xc75a6585a592459 0x35db5caeaa6aaa))
    (.mk (.pair 0xe35c2681c610319 0x38d74c269a279a) (.pair 0xe35d30aebbeb9a5 0x35ae37db5d3359) (.pair 0xbb599c5923881d9 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a18df6db 0x38d70ae689e699) (.pair 0xdb5caeaa689e699 0x35ae69a181c599) (.pair 0xbb59a175954d459 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2baefae6965 0x35d6b9a171e699) (.pair 0xe35c34c2ba24820 0x35ae68637db5d9) (.pair 0xcb5aa689e696499 0x35d75ae689e699))
    (.mk (.pair 0xe35c268df6d74d9 0x35d70c2b9a37db) (.pair 0xe35d30ae8920820 0x35baa9a279a599) (.pair 0xbb599f6d748d259 0x35d78d74c2faea))
    (.mk (.pair 0xe35c2ba2481c820 0x38d709a1759559) (.pair 0xd35c2685c614419 0x35ae685c72071b) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2faea9a5860 0x35d6baa6961820) (.pair 0xdf5c30c30c30cf3 0x35ae685c614419) (.pair 0xc75a619616d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2685c614419 0x35d70ae59a279a) (.pair 0xe35d30aa689e699 0x35ae171e696499) (.pair 0xbb599c5d33cb1d9 0x35d75be6ae78df))
    (.mk (.pair 0xe35c2b85c79a599 0x38d70aefae585d) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a585b5d9))
    (.mk (.pair 0xe35c2b9a1718519 0x35d6b8df6d74d9) (.pair 0xd35c309a0718519 0x35ae67db5d3299) (.pair 0xcb5aa689e696499 0x35e35c34c2a9a2))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b961820) (.pair 0xe35d30b69961759 0x35ae37db5d32d9) (.pair 0xcb5aa689e692599 0x35d75df5beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b99c614419 0x38d70aea9a0719) (.pair 0xdb5caeaa689e699 0x35ba69a6aa6965) (.pair 0xc35a24720717599 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb6996175b 0x35d6b9a1861965) (.pair 0xe35c34c2da6585d 0x35ae68df6d74d9) (.pair 0xbf59e37db5d1359 0x35d75ae6a2481c))
    (.mk (.pair 0xe35c269616d7599 0x36d70c32baa9a2) (.pair 0xe35d30ae681c619 0x35ae37db5d3319) (.pair 0xcf5ae78df6d7459 0x35d78d70aa6965))
    (.mk (.pair 0xe35c2b9a69aa9a5 0x38d709a1759559) (.pair 0xd35c2a99c89e699 0x35b28920718519) (.pair 0xbb59a16d74cf2d9 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae6861965 0x35d6b9a179a599) (.pair 0xe35c30d30b69961 0x35ae685b5d33d9) (.pair 0xc75a6186585c820 0x35e35c2fae585d))
    (.mk (.pair 0xe35c2685e696499 0x36d72baa9a2820) (.pair 0xe35d309a689e699 0x35ae185d655459) (.pair 0xbb599c5d33cb1d9 0x35d75beb8678df))
    (.mk (.pair 0xe35c2b85c614419 0x38d70b69961759) (.pair 0xdb5caeaa689e699 0x35baa9a1718519) (.pair 0xbb59a171648e299 0x35d6eaa689e81f))
    (.mk (.pair 0xe35c2b9a17165d9 0x35d6ca2481c599) (.pair 0xd35c30aa672279b 0x35ae67db5d3299) (.pair 0xcf5ae78df6d7459 0x35e35d309a08a0))
    (.mk (.pair 0xe35c29961759559 0x38d74c2bb69961) (.pair 0xe35d30beb9a1965 0x35ae481c614419) (.pair 0xbb599d65544d219 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1718519 0x38d70ae68df6d9) (.pair 0xd35c29861961820 0x35ba6aa686071b) (.pair 0xc35a2481c5d2399 0x35d6c9a8920719))
    (.mk (.pair 0xe35c2bbebaa6860 0x35d6b9a1759559) (.pair 0xe35c34c269a279a 0x35ae696181c5d9) (.pair 0xbb59a279a592459 0x35d75ae689e699))
    (.mk (.pair 0xe35c2686585b5d9 0x38d70d30ae68a0) (.pair 0xe35d30ae689e699 0x35ae37db5d32d9) (.pair 0xbb599d65544d259 0x35d75d6b8678df))
    (.mk (.pair 0xe35c2baa685c619 0x38d709a37db5d9) (.pair 0xd35c2685c6133d9 0x35b28920718519) (.pair 0xbb59a161440c219 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae586071b 0x35d6b9a6a2481c) (.pair 0xd35c30c2a99c8a0 0x35ae685c71e699) (.pair 0xc75a61961759559 0x35e35c2685d659))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae696171b) (.pair 0xe35d309e37d86db 0x35ae185d655459) (.pair 0xbb599e69648c219 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70beba24820) (.pair 0xd35c2681c614419 0x35baa9a585c5d9) (.pair 0xbb59a1759551359 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2b99c85d659 0x35d6b86585c820) (.pair 0xd35c30a61865860 0x35ae78df6d7499) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2686279a) (.pair 0xe35d30aefaea9a5 0x35ae37db5d3359) (.pair 0xbb599c5d33cb1d9 0x35d75d6fae69e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a586071b 0x38d70ae18df6db) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa681c619))
    (.mk (.pair 0xe35c2baeb9a0860 0x35d6b9a279a599) (.pair 0xe35c34c2b9a279a 0x35ae68618df6db) (.pair 0xbf59e37db5d33d9 0x35d75ae585d659))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaaa9a5) (.pair 0xe35d30aea9a1719 0x35ae37db5d3359) (.pair 0xcb5aa689e692599 0x35d76d70caeaa6))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a071c820) (.pair 0xd35c2685d655459 0x35b28920718519) (.pair 0xbb59a15d238a199 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae69a8920 0x35d6baa685c619) (.pair 0xd35c30c30aa49a2 0x35baa9a279a599) (.pair 0xc75a619617174d9 0x35e35c2ba2481c))
    (.mk (.pair 0xe35c2685c611459 0x36d72baa9a279b) (.pair 0xe35d309a1759559 0x35ae172279a599) (.pair 0xbb599c5d238a199 0x35d75beb9278df))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda6585d) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xc75a6585d655459 0x35d6b9a37db5d9))
    (.mk (.pair 0xe35c2b9a179a599 0x35d6b961759559) (.pair 0xd35c30a6585d659 0x35ae67db5d3299) (.pair 0xdf5beb9e37d76db 0x35e35c30c34c2f))
    (.mk (.pair 0xe35c26820716499 0x38d74c2b9a279b) (.pair 0xe35d30ae6721759 0x35ae37db5d32d9) (.pair 0xbb599c61440c219 0x35d75e35c2b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d70ae6aa6860) (.pair 0xd35c299616d74d9 0x35b269a8920820) (.pair 0xbb59a271c71e699 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bb6996175b 0x35d6b9a585b5d9) (.pair 0xe35c34c2bbebaaa 0x35ae68df6d74d9) (.pair 0xbb59a1759551359 0x35d75aeb9e37db))
    (.mk (.pair 0xe35c26961759559 0x38d70c34c2a9a5) (.pair 0xe35d30ae6961820 0x35ae37db5d3319) (.pair 0xbf59e37db5d1359 0x35d78d70aebbef))
    (.mk (.pair 0xe35c2b9a685b71b 0x38d709a176071b) (.pair 0xd35c2689e696499 0x35ae78df6d7459) (.pair 0xbb59a161440c219 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae685d6db 0x35d6ba2481c619) (.pair 0xe35c30d30ae689e 0x35ae685b5d3319) (.pair 0xbf59e18637db5d9 0x35e35c2da6585d))
    (.mk (.pair 0xe35c26860717599 0x35d70ae6a24820) (.pair 0xe35d309a689e699 0x35ae181c5d3399) (.pair 0xbb599c5d2389159 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85d655459 0x38d70ae69616d9) (.pair 0xdb5caeaa689e699 0x35baa9a279a599) (.pair 0xbb59a175954d459 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2da6596171b 0x35d6b9617174d9) (.pair 0xd35c30a6585d659 0x35ae681c614419) (.pair 0xc75a6585c5d33d9 0x35e35d30b69965))
    (.mk (.pair 0xe35c2681c614459 0x38d74c2fae5860) (.pair 0xe35d30beb9a6aaa 0x35ae37db5d3259) (.pair 0xbb59a0718510319 0x35d75d75e35d34)))


def pot7Sub5 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a279a599 0x38d70ae685c820) (.pair 0xd35c2986585c5d9 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6e9aa9a1965))
    (.mk (.pair 0xe35c2bbeb861759 0x37d6fae78df6db) (.pair 0xe35c34c2689c79b 0x35ae69616d74d9) (.pair 0xbb59a171648e319 0x35d75ae675e699))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d30aa689e) (.pair 0xe35d30ae179a599 0x35ae37db5d3359) (.pair 0xbb599c5d2388259 0x35d75d6b9a78df))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a1865860) (.pair 0xd35c29961759559 0x35b28920718519) (.pair 0xbb59a169648d219 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a892071b) (.pair 0xd35c30c29961759 0x35ae686279a599) (.pair 0xbb59a185c614419 0x35e35c26961820))
    (.mk (.pair 0xe35c2685c614419 0x35d70ae685d659) (.pair 0xe35d309a081c599 0x35ae17db5d3399) (.pair 0xcb5aa689e692599 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70beb961759) (.pair 0xd35c2681c612399 0x35baa9a37db5d9) (.pair 0xbb59a1718510319 0x35d6b9a181c599))
    (.mk (.pair 0xe35c2b9a0718519 0x35d6b8678df6db) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2a9a279a) (.pair 0xe35d30aeda6585d 0x35baa9a279a599) (.pair 0xbb599c59238a199 0x35d75d6b9619e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae585d659) (.pair 0xd35c2685d655459 0x35b26a2481c619) (.pair 0xbb59a279a592319 0x35d6eaa68637db))
    (.mk (.pair 0xe35c2baebb69965 0x35d6b9a1759559) (.pair 0xe35c34c2b9a5860 0x35ae686586071b) (.pair 0xbb59a171748e299 0x35d75ae5861965))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae6a2481c 0x35ae585d655459) (.pair 0xbb599f6d7388259 0x35d76d72baa9a2))
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d709a1759559) (.pair 0xd35c2685c614419 0x35beb8678df6db) (.pair 0xbb59a15d238a199 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae8920719 0x35d6baa681c619) (.pair 0xe35c30c34c2b9a2 0x35baa9a279a599) (.pair 0xc75a6196179a599 0x35e35c2b9a279a))
    (.mk (.pair 0xe35c29961759559 0x35d70ae585d659) (.pair 0xe35d309a189e699 0x35ae171c71e699) (.pair 0xbb599d65544d219 0x35d75beb9e18e0))
    (.mk (.pair 0xe35c2b860717499 0x38d70aebbebaaa) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbf59e37db5d2359 0x35d6b9a18df6d9))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b961759559) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3319) (.pair 0xd35b2891c81c599 0x35db5c32baa9a2))
    (.mk (.pair 0xe35c2671c79a599 0x38d74c2ba2481c) (.pair 0xe35d30b69965860 0x35ae37db5d32d9) (.pair 0xbb59a0718510319 0x35d75e35d30aea)))
  (.mk
    (.mk (.pair 0xe35c2b9a279a599 0x38d70ae8920719) (.pair 0xd35c29961759559 0x35ba69aa9a1719) (.pair 0xbb59a271e696599 0x35d6b9a171e699))
    (.mk (.pair 0xe35c2bb6996175b 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae6aaa 0x35ae69e37db5d9) (.pair 0xd75b69961759559 0x35d75aea9a37db))
    (.mk (.pair 0xe35c2696181c5d9 0x36d70c30c32baa) (.pair 0xe35d30ae689e699 0x35ae585d655459) (.pair 0xbb599f6d748c359 0x35d78d70ae78e0))
    (.mk (.pair 0xe35c2b9aa9a0719 0x38d709a1759559) (.pair 0xd35c29961759559 0x35b28920718519) (.pair 0xbb59a15d238a199 0x35d6b85c79a599))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30aa689e 0x35ae685b5d3319) (.pair 0xc75a618619616d9 0x35e35c2bbeb9a5))
    (.mk (.pair 0xe35c2685c71e699 0x35d70ae8920719) (.pair 0xe35d309a18df6db 0x35ae181c5d3399) (.pair 0xbb599c5d33cb1d9 0x35d75be6ae78df))
    (.mk (.pair 0xe35c2b85d655459 0x38d70ae78df6db) (.pair 0xd35c2681c612399 0x35baa9a171e699) (.pair 0xbb59a17174cf2d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a585c5d9 0x35d6b9a279a599) (.pair 0xd35c30aa689779b 0x35ae685d655459) (.pair 0xc75a6585c5d33d9 0x35e35d30ae689e))
    (.mk (.pair 0xe35c278df6d7499 0x38d74c2da65860) (.pair 0xe35d30beb961759 0x35ae689e696499) (.pair 0xbb59a175954d459 0x35d75d77d6faea)))
  (.mk
    (.mk (.pair 0xe35c2b9a179a599 0x38d70ae685d659) (.pair 0xd35c2a86689e699 0x35ba6aa6961820) (.pair 0xcf5ae78df6d7599 0x35d6e9a69a6aa9))
    (.mk (.pair 0xe35c2bbeb9a175b 0x35d6b9a081c599) (.pair 0xe35c34c2682279b 0x35ae69617174d9) (.pair 0xbf59e37db5d33d9 0x35d75ae68a5860))
    (.mk (.pair 0xe35c268618df6db 0x38d70d30b69961) (.pair 0xe35d30ae1759559 0x35ae37db5d3319) (.pair 0xbb599d65544d259 0x35d77d6faea9a5))
    (.mk (.pair 0xe35c2baa68df6d9 0x38d709a585b5d9) (.pair 0xd35c2685c614419 0x35b28920718519) (.pair 0xbb59a279a592319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae37d86db 0x35d6b9aa9a37db) (.pair 0xdb5c30caeaa689e 0x35ae6861759559) (.pair 0xbb59a189e692599 0x35e35c2a9a279a))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae685d820) (.pair 0xe35d3099e696499 0x35ae17db5d3319) (.pair 0xbb599c61440c219 0x35d75be1ae78df))
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d70beb9a5860) (.pair 0xd35c2681c614419 0x35baa9a1861965) (.pair 0xbb59a1759551359 0x35d6b9a1718519))
    (.mk (.pair 0xe35c2b9a0718519 0x35d6b8619616d9) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35d75c2baa681c))
    (.mk (.pair 0xe35c2689e696499 0x38d74c269a279b) (.pair 0xe35d30aebaeda65 0x35ae37db5d3359) (.pair 0xbb599c59238a199 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a1961820 0x38d70ae1718519) (.pair 0xd35c278df6d74d9 0x35ae69a179a599) (.pair 0xbb59a279a592399 0x35d6eaa685c619))
    (.mk (.pair 0xe35c2baefae585d 0x35d6b9a181c5d9) (.pair 0xe35c34c2b9a8920 0x35ae68637db5d9) (.pair 0xbb59a279a592459 0x35d75b2891e820))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae892071b 0x35ae37db5d3359) (.pair 0xbb599f6d748d319 0x35d78d74c2a9a5))
    (.mk (.pair 0xe35c2b9a181c6db 0x38d70aa689e699) (.pair 0xd35c2685c6133d9 0x35ae685c81c599) (.pair 0xbb59a175954d459 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2faea9a0719 0x35d6baa6865860) (.pair 0xe35c30c30d30aea 0x35ae685c5d33d9) (.pair 0xc75a619615d14d9 0x35e35c2b9a1965))
    (.mk (.pair 0xe35c2685c614419 0x35d70ae58637db) (.pair 0xe35d309e37d86db 0x35ae172279a599) (.pair 0xbb599c614408319 0x35d75b26a248e0))
    (.mk (.pair 0xe35c2b85c71c820 0x38d70aefae6aaa) (.pair 0xd35c2681c614419 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a585c820))
    (.mk (.pair 0xe35c2b9a1718599 0x35d6b9a279a599) (.pair 0xd35c3099e696499 0x35ae67db5d32d9) (.pair 0xcb5aa689e696499 0x35e35c34c2baaa))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b9a279b) (.pair 0xe35d30b69961759 0x35ae37db5d3259) (.pair 0xbb59a279a592359 0x35d75df5beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70aea9a171b) (.pair 0xd35c2ca2472071b 0x35b269a6a2481c) (.pair 0xc75a65721759559 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a18df6db) (.pair 0xe35c34c2da65965 0x35ae69a279a599) (.pair 0xc35a2481c614419 0x35d75ae69aa9a5))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baa9a5) (.pair 0xe35d30ae689e699 0x35ae689e696499) (.pair 0xdf5beb9e37d76da 0x35d78d70ae78df))
    (.mk (.pair 0xe35c2b9a6aa6860 0x38d70ae78df6db) (.pair 0xd35c2a99c89e699 0x35ae685c5d33d9) (.pair 0xbb59a16d74cf2d9 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae68df6db 0x35d6ba2481c820) (.pair 0xe35c30d30bebaaa 0x35ae685c614419) (.pair 0xc75a6186585c6db 0x35e35c2faea9a5))
    (.mk (.pair 0xe35c2685e696599 0x35d70aea9a5860) (.pair 0xe35d309a586071b 0x35ae19a279a599) (.pair 0xbb599c5d238a199 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85d655459 0x38d70ae682175b) (.pair 0xd35c2685d655459 0x35baa9a279a599) (.pair 0xbb59a171238a199 0x35d6fae19e37db))
    (.mk (.pair 0xe35c2b9a37db5d9 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xdf5beb9e37d76db 0x35e35d30aa689e))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2bbeb961) (.pair 0xe35d30beb9a075b 0x35ae37db5d3319) (.pair 0xbb599f6d74cf2d9 0x35d75d75be6aea)))
  (.mk
    (.mk (.pair 0xe35c2b9a16d7599 0x38d70ae69616d9) (.pair 0xd35c29861865860 0x35ba6aa685c619) (.pair 0xc35a2481c5d2399 0x35d6c9a8920719))
    (.mk (.pair 0xe35c2bbeba2481c 0x35d6b99e696499) (.pair 0xe35c34c268637db 0x35ae696179a599) (.pair 0xbf59e37db5d33d9 0x35d75ae685d659))
    (.mk (.pair 0xe35c268a586071b 0x38d70d30ae58a0) (.pair 0xe35d30ae1759559 0x35ae37db5d3319) (.pair 0xbb599d65544d259 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa685c820 0x38d709a37db5d9) (.pair 0xd35c2685c6133d9 0x35b28920718519) (.pair 0xbb59a161440c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae185d659 0x35d6b9a69aa9a5) (.pair 0xd35c30c2a99c89e 0x35ae685c81c5d9) (.pair 0xbf59e18df6d74d9 0x35e35c2672279a))
    (.mk (.pair 0xe35c278df6d7599 0x35d70ae78e1965) (.pair 0xe35d30aa689e699 0x35ae17db5d3399) (.pair 0xbb599e69648d319 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70beb9a8920) (.pair 0xd35c29961759559 0x35baa9a585b5d9) (.pair 0xbb59a1718510319 0x35d6b9a1718519))
    (.mk (.pair 0xe35c2b99c72071b 0x35d6b8678df6db) (.pair 0xd35c30aa19a279a 0x35beb9e37db5d9) (.pair 0xc75a6585b5d33d9 0x35db5caeaa68a0))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2a9a279a) (.pair 0xe35d30aefae6860 0x35ae585d655459) (.pair 0xbb599c592388119 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585c5d9 0x38d70ae179a599) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a1759551359 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2baeda6585d 0x37d6fae78df6db) (.pair 0xe35c34c2b961759 0x35ae6861961820) (.pair 0xbf59e37db5d33d9 0x35d75ae689e699))
    (.mk (.pair 0xe35c269e37db5d9 0x36d70caeaa68a0) (.pair 0xe35d30aea9a37db 0x35ae37db5d3359) (.pair 0xbb59a279a592359 0x35d76d70c32baa))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709dc8df6db) (.pair 0xd35c29961759559 0x35ae685e696499) (.pair 0xbb59a15d33cb1d9 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae6aa6965 0x35d6baa685c619) (.pair 0xdb5c30c32baa9a2 0x35ae685c5d33d9) (.pair 0xc75a619617174d9 0x35e35c2b9a6aaa))
    (.mk (.pair 0xe35c2685c611359 0x35d70b2892071b) (.pair 0xe35d309a1759559 0x35ae1721759559) (.pair 0xbb599c5d33cb1d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda65965) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xcf5ae78df6d7599 0x35d6b9a37db5d9))
    (.mk (.pair 0xe35c2b9a171e699 0x35d6b9a279a599) (.pair 0xd35c309a0718519 0x35ae681c614419) (.pair 0xd35b28920716499 0x35e35c30d30bef))
    (.mk (.pair 0xe35c26720717499 0x38d74c2b9a37db) (.pair 0xe35d30b69961759 0x35ae37db5d3319) (.pair 0xbb599c61440c219 0x35d75e35c2faea)))
  (.mk
    (.mk (.pair 0xe35c2b99e696499 0x38d70ae6a2481c) (.pair 0xd35c299616d74d9 0x35b269a892071b) (.pair 0xc35a2471c81c5d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2bae6961820 0x35d6b9a586071b) (.pair 0xe35c34c2baebbef 0x35ae68df6d74d9) (.pair 0xbb59a1759551359 0x35d75aeb9e37db))
    (.mk (.pair 0xe35c269617164d9 0x38d70c34c2b9a5) (.pair 0xe35d30ae6865860 0x35ae37db5d3219) (.pair 0xcb5aa689e696499 0x35d78d70b69961))
    (.mk (.pair 0xe35c2b9a8920719 0x38d709a181c599) (.pair 0xd35c2689e696499 0x37cefae78df6db) (.pair 0xbb59a1718510319 0x35d6b86689e699))
    (.mk (.pair 0xe35c2fae686071b 0x35d6ba2481c619) (.pair 0xe35c30d30ae6aaa 0x35ae685b5d3319) (.pair 0xbf59e18637db5d9 0x35e35c2da6585d))
    (.mk (.pair 0xe35c26861759559 0x35d70ae69a8920) (.pair 0xe35d309a37db5d9 0x35ae181c5d3399) (.pair 0xbb599c5d23870d9 0x35d75ae685d659))
    (.mk (.pair 0xe35c2b8df6d7499 0x38d70ae68637db) (.pair 0xd35c2681c614419 0x35baa9a1759559) (.pair 0xbb59a171440c219 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2da65861965 0x35d6b961759559) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xcb5aa689e696499 0x35e35d30beb9a5))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2fae8920) (.pair 0xe35d30bebaa681c 0x35ae37db5d32d9) (.pair 0xbb599c592388119 0x35d75d75d77cef)))


def pot7Sub6 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae78df6db) (.pair 0xd35c2986585b5d9 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2bbeb961759 0x35d6b9e37db5d9) (.pair 0xe35c34c2689c79b 0x35ae69616d74d9) (.pair 0xbb59a171648e299 0x35d75ae689e699))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d309a18a0) (.pair 0xe35d30ae171c820 0x35ae37db5d3319) (.pair 0xbb599d65544d319 0x35d75d6b9a279a))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a18df6d9) (.pair 0xd35c29961759599 0x35b28920718519) (.pair 0xbb59a1759551359 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a892071b) (.pair 0xd35c30c29961759 0x35ae685e696499) (.pair 0xbf59e18df6d74d9 0x35e35c2a9a5860))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d3099c89e699 0x35ae17db5d3359) (.pair 0xbb59a279a592359 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b85c613359 0x38d70beb961759) (.pair 0xd35c29961759559 0x35baa9a37db5d9) (.pair 0xcb5aa689e696499 0x35d6b9a189e699))
    (.mk (.pair 0xe35c2b9a0718519 0x35d6b8637db5d9) (.pair 0xd35c30b2891c820 0x35baa9a279a599) (.pair 0xc75a6585b5d33d9 0x35d75c2b9a1820))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2681d820) (.pair 0xe35d30aeda6585d 0x35b69961759559) (.pair 0xbb599c5d33cb1d9 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae585d659) (.pair 0xdb5caeaa689e699 0x35b26a2481c619) (.pair 0xbb59a1718510319 0x35d6eaa68df6d9))
    (.mk (.pair 0xe35c2baebbeb9a5 0x35d6b9a279a599) (.pair 0xe35c34c2b9a279a 0x35ae686585c5d9) (.pair 0xbb59a17174cf2d9 0x35d75ae19e37db))
    (.mk (.pair 0xe35c268df6d7599 0x36d70caeaa689e) (.pair 0xe35d30ae69aa9a5 0x35baa9a279a599) (.pair 0xbb599f6d744d259 0x35d76d72baa9a5))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a1759559) (.pair 0xd35c2685c614419 0x35ae6860716499) (.pair 0xbb59a15d2389119 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae8920820 0x35d6baa681c619) (.pair 0xe35c30c34c2faea 0x35b69961759559) (.pair 0xc75a6196171c820 0x35e35c2b9a279a))
    (.mk (.pair 0xe35c2685d655459 0x36d72baa9a279b) (.pair 0xe35d309a189e699 0x35ae171c81c5d9) (.pair 0xbb599f6d74cf2d9 0x35d75beb9a78e0))
    (.mk (.pair 0xe35c2b8637db5d9 0x38d70aebaebbee) (.pair 0xd35c2681c614419 0x35baa9a0718519) (.pair 0xbf59e37db5d1359 0x35d6b9a19616d9))
    (.mk (.pair 0xe35c2b9a1718599 0x35d6b8df6d74d9) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xcb5aa689c79a599 0x35d75c30ae59a5))
    (.mk (.pair 0xe35c2671c72071b 0x38d74c2b9aa9a5) (.pair 0xe35d30ae68df6d9 0x35ae37db5d3319) (.pair 0xbb59a175954d459 0x35d75db5caeaa6)))
  (.mk
    (.mk (.pair 0xe35c2b99c614419 0x38d70ae8920719) (.pair 0xd35c2b9e37d76db 0x35ba69aa9a37db) (.pair 0xbb59a271e696499 0x35d6ca2489e699))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae685d 0x35ae685d655459) (.pair 0xc75a6585d655459 0x35d75aea9a0719))
    (.mk (.pair 0xe35c2696179a599 0x38d70c30d30aa6) (.pair 0xe35d30ae689e699 0x35ae37db5d3219) (.pair 0xbb59a1759551359 0x35d78d70ae58e0))
    (.mk (.pair 0xe35c2b9aa9a171b 0x38d70aa689e699) (.pair 0xd35c28920717499 0x35ae689e696499) (.pair 0xbb59a15d238a199 0x35d6b85c71e699))
    (.mk (.pair 0xe35c2fae681c619 0x35d6b9e37db5d9) (.pair 0xe35c30d30aa6965 0x35ae685c614419) (.pair 0xbf59e18618637db 0x35e35c2baeda65))
    (.mk (.pair 0xe35c2685c81c5d9 0x35d70ae8920719) (.pair 0xe35d30aa6961820 0x35ae181c5d3399) (.pair 0xbb599d65544d1d9 0x35d75ae6861965))
    (.mk (.pair 0xe35c2b85c614419 0x38d70b6996175b) (.pair 0xd35c2689e694599 0x35baa9a181c5d9) (.pair 0xbb59a1712389159 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a585b5d9 0x35d6ca2475c820) (.pair 0xd35c309a1718519 0x35ae67db5d3299) (.pair 0xc75a6585c5d33d9 0x35e35d30aea9a5))
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d74c2da65860) (.pair 0xe35d30beb86175b 0x35ae585d655459) (.pair 0xbb599c5d33cb1d9 0x35d75d78d70d34)))
  (.mk
    (.mk (.pair 0xe35c2b9a172071b 0x38d70ae685d659) (.pair 0xd35c278637db5d9 0x35ba6aa6865860) (.pair 0xd75b69961759559 0x35d6e9a6aa681c))
    (.mk (.pair 0xe35c2bbeb9a1965 0x35d6b99c79a599) (.pair 0xe35c34c2a9a279b 0x35ae69617174d9) (.pair 0xbb59a1759551359 0x35d75ae68df6d9))
    (.mk (.pair 0xe35c26861961820 0x38d70d30beb961) (.pair 0xe35d30ae689e699 0x35ae689e696499) (.pair 0xbb599d65544d259 0x35d75d6bae78e0))
    (.mk (.pair 0xe35c2baa69616d9 0x38d709a585c820) (.pair 0xd35c2685c614419 0x35b28920718519) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9aa9a0719) (.pair 0xd35c30c2a86689e 0x35ae6860716499) (.pair 0xbf59e18df6d74d9 0x35e35c2685d659))
    (.mk (.pair 0xe35c2685c6133d9 0x36d72baa9a279b) (.pair 0xe35d309a1759559 0x35ae17db5d3319) (.pair 0xbb599c61440c219 0x35d75ae58678df))
    (.mk (.pair 0xe35c2b85d655459 0x38d70beb9a1759) (.pair 0xd35c2681c612399 0x35baa9a18df6db) (.pair 0xbb59a171748e299 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9e37d86db 0x35d6b9618637db) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xcb5aa689e692599 0x35db5caeaa68a0))
    (.mk (.pair 0xe35c2685d655459 0x38d74c26861965) (.pair 0xe35d30aebb69961 0x35ae481c614419) (.pair 0xbb599c61440c219 0x35d75d6fa6b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a1865860 0x38d70ae689e699) (.pair 0xd35c278df6d74d9 0x35b26a2481c820) (.pair 0xbb59a279a592399 0x35d6eaa685e699))
    (.mk (.pair 0xe35c2baefaea9a5 0x35d6b9a179a599) (.pair 0xe35c34c2baa6965 0x35ae68637db5d9) (.pair 0xbb59a1718510319 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae685b71b 0x35ae37db5d3359) (.pair 0xbb59a175954d459 0x35d78d74c2b9a5))
    (.mk (.pair 0xe35c2b9a179a599 0x38d709a1759559) (.pair 0xd35c2685c612399 0x35ae685c79a599) (.pair 0xbb59a15d33cb1d9 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2faea9a1719 0x35d6baa68df6d9) (.pair 0xdb5c30c30caeaa6 0x35ae685d655459) (.pair 0xc75a619616d74d9 0x35e35c2b9e3820))
    (.mk (.pair 0xe35c2685c612359 0x35d70ae19a279b) (.pair 0xe35d309a16d74d9 0x35ae171e696499) (.pair 0xbb599c5d238a199 0x35d75b269a8920))
    (.mk (.pair 0xe35c2b96181c6db 0x38d70aefae685d) (.pair 0xd35c2681c612399 0x35baa99c5d33d9) (.pair 0xbb59a1759551359 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2b9a1759559 0x35d6b9e37db5d9) (.pair 0xd35c309a0718519 0x35ae681c614419) (.pair 0xc75a6585c5d1499 0x35e35c34c2bbef))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b9a279b) (.pair 0xe35d30b69961820 0x35ae37db5d3219) (.pair 0xbb59a0718510319 0x35d75d75aeb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70aea9a1965) (.pair 0xd35c2ca2481c599 0x35ba69a69aa9a5) (.pair 0xc35a24720716499 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2bae6721759 0x35d6b9a2961820) (.pair 0xe35c34c2da6585d 0x35ae68df6d74d9) (.pair 0xbf59e37db5d2359 0x35d75ae6aa6860))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baa9a2) (.pair 0xe35d30ae689e699 0x35ae585d655459) (.pair 0xc75a6585d655459 0x35d78d709e18e0))
    (.mk (.pair 0xe35c2b9a6a2481c 0x38d70aa689e699) (.pair 0xd35c2891c72071b 0x35b28920718519) (.pair 0xbb59a16d74cf2d9 0x35d6b86689e699))
    (.mk (.pair 0xe35c2fae6961820 0x35d6b9e18df6db) (.pair 0xe35c30d30aebbef 0x35ae685b5d33d9) (.pair 0xc75a6186585b5d9 0x35e35c2fae6860))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a0719) (.pair 0xe35d309a585c5d9 0x35ae1961759559) (.pair 0xbb599c61440c219 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c613399 0x38d70b6996175b) (.pair 0xdb5caeaa689e699 0x35baa9a1718519) (.pair 0xbb59a1718510319 0x35d6b9a179a599))
    (.mk (.pair 0xe35c2b9a37db5d9 0x35d6ca2471c820) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585d655459 0x35e35d309a689e))
    (.mk (.pair 0xe35c278df6d7599 0x38d74c2baefaea) (.pair 0xe35d30beb9a1820 0x35ae37db5d3319) (.pair 0xbb599c5d33cb1d9 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae68637db) (.pair 0xd35c278618df6d9 0x35ba6aa685c619) (.pair 0xc35a2481c614419 0x35d6c9a89237db))
    (.mk (.pair 0xe35c2bbeb9a6aaa 0x35d6b9a1759559) (.pair 0xe35c34c269a279a 0x35ae696172071b) (.pair 0xcb5aa689e692599 0x35d75ae685c820))
    (.mk (.pair 0xe35c2686585c5d9 0x38d70d30ae8920) (.pair 0xe35d30ae689e699 0x35ae37db5d3359) (.pair 0xbb599f6d74cf2d9 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa685c6db 0x38d709a37db5d9) (.pair 0xd35c2685c614419 0x35baa9a279a599) (.pair 0xbb59a1718510319 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae185d659 0x35d6b9a6aa6860) (.pair 0xd35c30c29961759 0x35ae685c79a599) (.pair 0xbf59e18df6d7459 0x35e35c2a9a279a))
    (.mk (.pair 0xe35c29961759559 0x35d70ae68df6db) (.pair 0xe35d309a1759559 0x35ae17db5d3399) (.pair 0xbb59a175954d459 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b85c614419 0x38d70bebaa6965) (.pair 0xd35c2681c612399 0x35baa9a586071b) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a085d659 0x35d6b96585b5d9) (.pair 0xd35c30aa19a279a 0x35ae685d655459) (.pair 0xc75a6585b5d33d9 0x35d75c2b9668a0))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2a9a279a) (.pair 0xe35d30aefae585d 0x35ae37db5d3359) (.pair 0xbb599c59238a199 0x35d75d6f9ab9e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a585b5d9 0x38d70ae175e699) (.pair 0xd35c278df6d74d9 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baeda6585d 0x35d6b9a16d74d9) (.pair 0xe35c34c2b961820 0x35ae6861865860) (.pair 0xbf59e37db5d33d9 0x35d75ae585d659))
    (.mk (.pair 0xe35c2685d655459 0x35d70c2ba2481c) (.pair 0xe35d30aea9a0719 0x35ae37db5d3359) (.pair 0xbb59a0718510319 0x35d78d70d30aa6))
    (.mk (.pair 0xe35c2ba2481c619 0x38d7099c79a599) (.pair 0xd35c2a9a279969a 0x35ae685e696499) (.pair 0xbb59a15d2389159 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae6a2481c 0x35d6baa685c820) (.pair 0xdb5c30c32baa9a2 0x35ae685c5d33d9) (.pair 0xcf5ae19e37db5d9 0x35e35c2baa681c))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d309a1759559 0x35ae1720716499) (.pair 0xbb599c5d238a199 0x35d75b28920719))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda6585d) (.pair 0xd35c29961759559 0x35beb9e37db5d9) (.pair 0xd75b69961759559 0x35d6b9a37db5d9))
    (.mk (.pair 0xe35c2b9a181c5d9 0x35d6b9a279a599) (.pair 0xdb5c32baa9a279a 0x35ae685d655459) (.pair 0xd35b28920717499 0x35db5c30caeaaa))
    (.mk (.pair 0xe35c277237d76db 0x38d74c2b9a279b) (.pair 0xe35d30b69961759 0x35ae37db5d32d9) (.pair 0xbb599c61440c219 0x35d75e35c2a9e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a279a599 0x38d70ae69a6aaa) (.pair 0xd35c299616d74d9 0x35b269a892071b) (.pair 0xbb59a271c79a599 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb69965860 0x35d6b9a585c5d9) (.pair 0xe35c34c2bb69961 0x35ae68df6d74d9) (.pair 0xbf59e37db5d33d9 0x35d75ae8920719))
    (.mk (.pair 0xe35c269617174d9 0x38d70c34c2da65) (.pair 0xe35d30ae68df6d9 0x35ae37db5d3319) (.pair 0xbf59e37db5d2459 0x35d78d70beb961))
    (.mk (.pair 0xe35c2b9a8920719 0x38d709a179a599) (.pair 0xd35c2689e696499 0x35ae685d655459) (.pair 0xbb59a15d2389159 0x35d6b86689e699))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30ae689e 0x35ae689e696499) (.pair 0xbf59e18637db6db 0x35e35c2da6585d))
    (.mk (.pair 0xe35c26860716499 0x36d72baaaa6965) (.pair 0xe35d309a689e699 0x35ae181c614419) (.pair 0xbb599c5d33cb1d9 0x35d75baa9a28e0))
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d70ae68df6d9) (.pair 0xd35c2681c612399 0x35baa9a279a599) (.pair 0xbb59a171544d1d9 0x35d6b9a0718519))
    (.mk (.pair 0xe35c2b9a18df6db 0x35d6b9e37db5d9) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xc75a6585c5d2459 0x35e35d30aeda65))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2fae6965) (.pair 0xe35d30beba24820 0x35ae37db5d3319) (.pair 0xbb599c592388119 0x35d75d75df3beb)))


def pot7Sub7 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9e37d76db 0x38d70ae685d659) (.pair 0xd35c2986585c820 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6e9aa9a1820))
    (.mk (.pair 0xe35c2bbeb961759 0x35d6b9a0717499) (.pair 0xe35c34c2686279a 0x35ae69616d74d9) (.pair 0xbf59e37db5d33d9 0x35d75ae689e699))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d309a68a0) (.pair 0xe35d30ae181c6db 0x35ae37db5d32d9) (.pair 0xbb599d65544d259 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a19616d9) (.pair 0xd35c278df6d7459 0x35ae685b5d33d9) (.pair 0xbb59a169648c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a8920719) (.pair 0xd35c30c2a99c89e 0x35ae685e696499) (.pair 0xbb59a185c5d24d9 0x35e35c268df6d9))
    (.mk (.pair 0xe35c2685c614419 0x35d70ae686071b) (.pair 0xe35d309a071c820 0x35ae17db5d3399) (.pair 0xbb59a0718510319 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b85c614419 0x38d70beb961820) (.pair 0xd35c29961759559 0x35baa9a37db5d9) (.pair 0xbb59a279a592459 0x35d6b9a171c820))
    (.mk (.pair 0xe35c2b9a0718519 0x35d6b8678df6db) (.pair 0xd35c30aa689c79b 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35d75c2b9a5860))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2a9a279b) (.pair 0xe35d30aeda6585d 0x35ae585d655459) (.pair 0xbb599c59238a199 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae689e699) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xcb5aa689e696499 0x35d6fae69e37db))
    (.mk (.pair 0xe35c2baebaeda65 0x35d6b9a1759559) (.pair 0xe35c34c2b9a279b 0x35ae686585b5d9) (.pair 0xbf59e37db5d33d9 0x35d75ae1961820))
    (.mk (.pair 0xe35c268df6d74d9 0x35d70c2b961965) (.pair 0xe35d30ae6aa6860 0x35b69961759559) (.pair 0xbb599f6d744d259 0x35d76d72baa9a2))
    (.mk (.pair 0xe35c2b9a279a599 0x38d709a279a599) (.pair 0xd35c2689e696499 0x35ae6860717499) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae892071b 0x35d6baa681c619) (.pair 0xe35c30c34c2a9a5 0x35ae685d655459) (.pair 0xc75a6196181c6db 0x35e35c2b8637db))
    (.mk (.pair 0xe35c278df6d7459 0x36d72baa9a279a) (.pair 0xe35d309a176071b 0x35ae171c79a599) (.pair 0xbb599c5d33cb1d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b860716499 0x38d70aebb69961) (.pair 0xd35c2681c614419 0x35baa9a279a599) (.pair 0xc35a2481c614419 0x35d6b9a18637db))
    (.mk (.pair 0xe35c2b9e37d86db 0x35d6b8df6d74d9) (.pair 0xdb5c32baa9a279a 0x35ae689e696499) (.pair 0xd35b2891c71c820 0x35db5c32baaaaa))
    (.mk (.pair 0xe35c2671c81c599 0x38d74c2baa6860) (.pair 0xe35d30ae69616d9 0x35ae37db5d3359) (.pair 0xbb599e69648c219 0x35d75db5c32baa)))
  (.mk
    (.mk (.pair 0xe35c2b99c6133d9 0x38d70ae8920719) (.pair 0xd35c299617174d9 0x35ba69aa9a0719) (.pair 0xbb59a271e696499 0x35d6ca2489e699))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae5860 0x35ae69a279a599) (.pair 0xcf5ae78df6d7459 0x35d75aeb9e37db))
    (.mk (.pair 0xe35c2696172071b 0x36d70c30caeaa6) (.pair 0xe35d30ae685c820 0x35ae37db5d32d9) (.pair 0xbb59a1759551459 0x35d78d70ae8920))
    (.mk (.pair 0xe35c2b9aa9a1965 0x38d709a1718519) (.pair 0xd35c2b9e37d76db 0x35ae685d655459) (.pair 0xbb59a15d238a199 0x35d6b85c89e699))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30aa689e 0x35ae685c614419) (.pair 0xbf59e18618df6d9 0x35e35c2bb69961))
    (.mk (.pair 0xe35c2685c79a599 0x35d70ae8920820) (.pair 0xe35d309a1865860 0x35ae181c5d3399) (.pair 0xbb59a1759551359 0x35d75be9ae78df))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70ae685e699) (.pair 0xd35c2681c612399 0x35baa9a179a599) (.pair 0xbb59a17174cf2d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a586071b 0x37d6fae78df6db) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xc75a6585c592459 0x35e35d30ae68a0))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2b9a0860) (.pair 0xe35d30beb961759 0x35ae37db5d3319) (.pair 0xbb599d65544d1d9 0x35d75d78d70aea)))
  (.mk
    (.mk (.pair 0xe35c2b9a181c599 0x38d70ae78e071b) (.pair 0xd35c278637db5d9 0x35ba6aa68df6d9) (.pair 0xc75a6585d655459 0x35d6c9a6a24820))
    (.mk (.pair 0xe35c2bbeb9a075b 0x35d6b99c71c820) (.pair 0xe35c34c2a9a279a 0x35be6ae78df6db) (.pair 0xbf59e37db5d33d9 0x35d75ae69616d9))
    (.mk (.pair 0xe35c26861865860 0x38d70d30aefaea) (.pair 0xe35d30ae585d659 0x35ae585d655459) (.pair 0xbb599d65544d259 0x35d75d6bae78df))
    (.mk (.pair 0xe35c2baa68637db 0x38d709a78df6db) (.pair 0xd35c2685c6133d9 0x35beb9e37db5d9) (.pair 0xcb5aa689e696499 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9aa9a171b) (.pair 0xdb5c30caeaa689e 0x35ae6860717499) (.pair 0xbf59e18df6d74d9 0x35e35c2685d820))
    (.mk (.pair 0xe35c2a9a279a599 0x35d70ae685d659) (.pair 0xe35d309a1759559 0x35ae189e696499) (.pair 0xbb599c61440c219 0x35d75ae185d659))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70beb9a175b) (.pair 0xd35c2681c614419 0x35baa9a1961820) (.pair 0xbb59a171748e299 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9e37db5d9 0x35d6b8618df6d9) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35d75c2b9a8920))
    (.mk (.pair 0xe35c2681c612459 0x38d74c269a279b) (.pair 0xe35d30aebbebaaa 0x35ae37db5d3359) (.pair 0xbb599c5d33cb1d9 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a18df6d9 0x38d70ae1759559) (.pair 0xd35c2685c614419 0x35ae69e18df6db) (.pair 0xbb59a279a592399 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baefae6860 0x35d6b9a172071b) (.pair 0xe35c34c2ba2481c 0x35ae68637db5d9) (.pair 0xcb5aa689e692599 0x35d75ae585d659))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa6965) (.pair 0xe35d30ae8920719 0x35ae481c614419) (.pair 0xbb599f6d748d259 0x35d78d74c2da65))
    (.mk (.pair 0xe35c2b9a171e699 0x38d70aa689e699) (.pair 0xd35c2685c612399 0x35b2892071c820) (.pair 0xbb59a165544d1d9 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2faea9a37db 0x35d6baa69616d9) (.pair 0xdb5c30c30c32baa 0x35ae685c614419) (.pair 0xc75a619615d24d9 0x35e35c2b9a1820))
    (.mk (.pair 0xe35c2689e696499 0x35d70ae19a279b) (.pair 0xe35d309a1759559 0x35ae171e696499) (.pair 0xbb599c5d238a1d9 0x35d75ba6aa6965))
    (.mk (.pair 0xe35c2b85c79a599 0x38d70aefae5860) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a585b5d9))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b961759559) (.pair 0xd35c309a0718519 0x35ae67db5d3219) (.pair 0xcb5aa689e696499 0x35e35c34c2a9a2))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b86279b) (.pair 0xe35d30ae685c6db 0x35ae37db5d3259) (.pair 0xc35a2481c614419 0x35d75d75ae69e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a0718519 0x38d70aea9a071b) (.pair 0xd35c2a9a279a599 0x35ba69a6aa6860) (.pair 0xc35a24720717499 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a1865860) (.pair 0xe35c34c2da65860 0x35ae68df6d74d9) (.pair 0xbf59e37db5d1359 0x35d75ae6a2481c))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baa9a5) (.pair 0xe35d30ae685d659 0x35ae37db5d3319) (.pair 0xcf5ae78df6d7499 0x35d78d709a78e0))
    (.mk (.pair 0xe35c2b9a69a6aa9 0x38d709a1718519) (.pair 0xd35c2891c81c599 0x35ae685d655459) (.pair 0xbb59a15d33cb1d9 0x35d6b85f6d74d9))
    (.mk (.pair 0xe35c2fae6865860 0x35d6b9a279a599) (.pair 0xe35c30d30b69961 0x35ae685b5d32d9) (.pair 0xc75a6186585e699 0x35e35c2fae585d))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a1719) (.pair 0xe35d309a585b5d9 0x35ae185d655459) (.pair 0xbb599c5d23880d9 0x35d75beb8678df))
    (.mk (.pair 0xe35c2b961759559 0x38d70b69961759) (.pair 0xd35c29961759559 0x35baa9a16d74d9) (.pair 0xbb59a17174cf2d9 0x35d6b99f71e699))
    (.mk (.pair 0xe35c2b9a37db5d9 0x37d6fae78df6db) (.pair 0xd35c30a2471c820 0x35ae67db5d32d9) (.pair 0xcf5ae78df6d7499 0x35e35d30aa689e))
    (.mk (.pair 0xe35c2b9e37d76db 0x38d74c2bb69965) (.pair 0xe35d30beb9a5860 0x35ae689e696499) (.pair 0xbb59a0718510319 0x35d75d75be5ae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1718519 0x38d70ae68df6d9) (.pair 0xd35c298619616d9 0x35ba6aa685c820) (.pair 0xc35a2481c5d2399 0x35d6c9a8920719))
    (.mk (.pair 0xe35c2bbebaa681c 0x35d6b9a1759559) (.pair 0xe35c34c269a279b 0x35ae696181c599) (.pair 0xbf59e37db5d33d9 0x35df5beb9e37db))
    (.mk (.pair 0xe35c2686585b5d9 0x38d70d30ae6965) (.pair 0xe35d30ae1718519 0x35ae37db5d3299) (.pair 0xbb599c5d33cb1d9 0x35d75d6b961965))
    (.mk (.pair 0xe35c2baa685c619 0x38d709a37db5d9) (.pair 0xd35c2685c614459 0x35baa9a279a599) (.pair 0xbb59a161440c219 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae171c820 0x35d6b9a6a2481c) (.pair 0xdb5c30caeaa689e 0x35ae685c72071b) (.pair 0xcf5ae19e37d76db 0x35e35c2a9a279a))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae6961820) (.pair 0xe35d30aa689e699 0x35ae17db5d3399) (.pair 0xbb599e69648c219 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70beba2481c) (.pair 0xd35c2681c612399 0x35baa9a585c5d9) (.pair 0xbb59a17174cf319 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b99c85d659 0x35d6b86585e699) (.pair 0xd35c309e18637db 0x35baa9a279a599) (.pair 0xc75a6585748e299 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2689e696499 0x38d74c2686279b) (.pair 0xe35d30aefae6aaa 0x35ae37db5d3359) (.pair 0xbb599c5923870d9 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585c820 0x38d70ae189e699) (.pair 0xdb5caeaa689e699 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa681c619))
    (.mk (.pair 0xe35c2baeda6585d 0x35d6b9a1759559) (.pair 0xe35c34c2b89c79b 0x35ae68618df6d9) (.pair 0xbf59e37db5d33d9 0x35d75ae689e699))
    (.mk (.pair 0xe35c268df6d7599 0x36d70caeaa6aaa) (.pair 0xe35d30aea9a171b 0x35ae37db5d3359) (.pair 0xc35a2481c614419 0x35d76d70caeaa6))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a075e699) (.pair 0xd35c2685d655459 0x35ae685e696499) (.pair 0xbb59a161440c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae69aa9a5 0x35d6bae78df6db) (.pair 0xdb5c30c32baa9a2 0x35ae685c614419) (.pair 0xc75a619617174d9 0x35e35c2ba24820))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d309e37d76db 0x35ae1720717499) (.pair 0xbb599c61440c219 0x35d75b289208e0))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda65860) (.pair 0xd35c29961759559 0x35baa9a0718519) (.pair 0xc75a6585d655459 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2b9a179a599 0x37d6fae78df6db) (.pair 0xd35c309a0718519 0x35ae67db5d32d9) (.pair 0xdf5beb9e37db5d9 0x35e35c30c30d33))
    (.mk (.pair 0xe35c26820716499 0x38d74c2b9a279b) (.pair 0xe35d30ae682175b 0x35ae37db5d3259) (.pair 0xbb599c61440c219 0x35d75e35c2b9e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae6aa681c) (.pair 0xd35c29961759559 0x35b269a8920719) (.pair 0xc35a2471c72071b 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bae68df6d9 0x35d6b9a585b5d9) (.pair 0xe35c34c2bbeb961 0x35ae68df6d74d9) (.pair 0xbb59a171748c359 0x35d75ae8920719))
    (.mk (.pair 0xe35c269e37d76db 0x38d70c34c2a9a2) (.pair 0xe35d30ae69616d9 0x35ae37db5d32d9) (.pair 0xbf59e37db5d1359 0x35d78d70aefaea))
    (.mk (.pair 0xe35c2b9a8920719 0x38d709a171c820) (.pair 0xd35c2689e696499 0x35ae78df6d7499) (.pair 0xbb59a1718510319 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30ae58a0 0x35ae685d655459) (.pair 0xbb59a18617165d9 0x35e35c2da6585d))
    (.mk (.pair 0xe35c26860717499 0x35d70ae6a2481c) (.pair 0xe35d309a37db5d9 0x35ae181c5d3399) (.pair 0xbb599c5d23871d9 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b85d655459 0x38d70b6996175b) (.pair 0xd35c2681c614459 0x35baa9a1718519) (.pair 0xbb59a1759551359 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2da65961820 0x35d6b961759559) (.pair 0xd35c30aa689d79b 0x35ae689e696499) (.pair 0xc75a6585c5d3459 0x35e35d30b69961))
    (.mk (.pair 0xe35c2689e696499 0x38d74c2fae585d) (.pair 0xe35d30beb9a8920 0x35ae37db5d3259) (.pair 0xbb599c59238a1d9 0x35d75d75df5beb)))


def pot7Sub8 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a1718519 0x38d70ae685f6db) (.pair 0xd35c2986585c6db 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6e9aa9a5860))
    (.mk (.pair 0xe35c2bbeb86175b 0x35d6b9e37db5d9) (.pair 0xe35c34c2a9a279a 0x35ae69616d74d9) (.pair 0xbb59a171648e299 0x35d75ae78637db))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d309a08a0) (.pair 0xe35d30ae179a599 0x35ae37db5d32d9) (.pair 0xbb599d65544d259 0x35d75d6b9a2965))
    (.mk (.pair 0xe35c2baa681c6db 0x38d709a18637db) (.pair 0xd35c2b9e37d76db 0x35ae685b5d33d9) (.pair 0xbb59a169648d219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a8920719) (.pair 0xdb5c30caeaa689e 0x35ae685e696499) (.pair 0xbf59e18df6d74d9 0x35e35c269616d9))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d3099c81c6db 0x35ae17db5d3399) (.pair 0xc35a2481c614419 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85d655459 0x38d70beb96175b) (.pair 0xd35c2681c614419 0x35baa9a37db5d9) (.pair 0xbb59a1718510319 0x35d6fae19e37db))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8637db5d9) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585954e459 0x35d75c2b9a18a0))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2685d659) (.pair 0xe35d30aeda65965 0x35ae78df6d7459) (.pair 0xbb599c61440c219 0x35d75d6f96b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae78df6db) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a279a592459 0x35d6eaa6861965))
    (.mk (.pair 0xe35c2baebb69961 0x37d6fae78df6db) (.pair 0xe35c34c2b9a37db 0x35ae686585c820) (.pair 0xbb59a171748e319 0x35d75ae1865860))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae6a2481c 0x35ae585d655459) (.pair 0xbb599f6d744d259 0x35d76d72baa9a5))
    (.mk (.pair 0xe35c2b9a1759559 0x38d70aa689e699) (.pair 0xd35c2685c613459 0x35ae78637db5d9) (.pair 0xbb59a15d33cb1d9 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae685b71b 0x35d6baa681c619) (.pair 0xe35c30c34c2b9a5 0x35ae78df6d7459) (.pair 0xc75a6196179a599 0x35e35c2b9a279a))
    (.mk (.pair 0xe35c2b9e37d76db 0x35d70ae585d659) (.pair 0xe35d309a181c599 0x35ae171c72071b) (.pair 0xbb599d65544d319 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b86279a599 0x38d70aebbeb961) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbf59e37db5d2359 0x35d6b9a18df6d9))
    (.mk (.pair 0xe35c2b9a1718519 0x35d6b89e696499) (.pair 0xd35c309a0718519 0x35ae685d655459) (.pair 0xd35b2891c81c6db 0x35db5c32baa9a2))
    (.mk (.pair 0xe35c2671c79a599 0x38d74c2ba2481c) (.pair 0xe35d30ae68637db 0x35ae37db5d3319) (.pair 0xbb599e69648d219 0x35d75e35d30aa6)))
  (.mk
    (.mk (.pair 0xe35c2b99c614419 0x38d70ae892071b) (.pair 0xd35c29961759559 0x35ba69aa9a171b) (.pair 0xbb59a271e696499 0x35d6ca248237db))
    (.mk (.pair 0xe35c2bb69961820 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae8920 0x35ae6961759559) (.pair 0xdf5beb9e37d76db 0x35d75aea9a1965))
    (.mk (.pair 0xe35c2696181c599 0x38d70c30c34c2f) (.pair 0xe35d30ae685c6db 0x35ae37db5d3359) (.pair 0xbb59a1759551359 0x35d78d70ae6965))
    (.mk (.pair 0xe35c2b9aa9a071b 0x38d70aa689e699) (.pair 0xd35c28920716499 0x35b28920718519) (.pair 0xbb59a15d23890d9 0x35d6b85c89e699))
    (.mk (.pair 0xe35c2fae685d659 0x35d6b9a279a599) (.pair 0xe35c30d309a18a0 0x35ae685b5d33d9) (.pair 0xc75a6186196171b 0x35e35c2bbebaaa))
    (.mk (.pair 0xe35c2685c72071b 0x35d70ae892071b) (.pair 0xe35d309a18df6d9 0x35ae181c5d3399) (.pair 0xbb599c5d33cb1d9 0x35d75ae69e18e0))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70b69961759) (.pair 0xd35c2681c612399 0x35baa9a172071b) (.pair 0xbb59a171238a199 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a585c5d9 0x35d6b9a279a599) (.pair 0xdb5c32baa9a279a 0x35ae681c614419) (.pair 0xc75a6585c592399 0x35e35d30ae689e))
    (.mk (.pair 0xe35c278df6d7599 0x38d74c2da6585d) (.pair 0xe35d30beb961759 0x35baa9a279a599) (.pair 0xbb59a1759551359 0x35d75d77d6fae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a179a599 0x38d70ae689e699) (.pair 0xd35c278637db5d9 0x35ba6aa69616d9) (.pair 0xcf5ae78df6d7459 0x35d6c9a69a8920))
    (.mk (.pair 0xe35c2bbeb9a1820 0x35d6b9dc8df6db) (.pair 0xe35c34c2681c820 0x35ae69617174d9) (.pair 0xbb59a175954e459 0x35d75ae68637db))
    (.mk (.pair 0xe35c268618df6d9 0x38d70d30b69965) (.pair 0xe35d30ae585d659 0x35ae37db5d3319) (.pair 0xbb599d65544d259 0x35d75d6b9a6aaa))
    (.mk (.pair 0xe35c2baa68df6d9 0x38d709a585b5d9) (.pair 0xd35c29961759559 0x35b28920718519) (.pair 0xbb59a279a592459 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae585d659 0x37d6faea9a1965) (.pair 0xdb5c30caeaa689e 0x35beb8678df6db) (.pair 0xbf59e18df6d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2685c614419 0x35d70ae676279a) (.pair 0xe35d309a1759559 0x35ae185d655459) (.pair 0xbb599c61440c219 0x35d75ae19a279a))
    (.mk (.pair 0xe35c2b961759559 0x38d70beb9a37db) (.pair 0xd35c2681c612399 0x35baa9a1865860) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b86196171b) (.pair 0xd35c30aa689b79b 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35d75c2baa6965))
    (.mk (.pair 0xe35c2a9a279a599 0x38d74c26961820) (.pair 0xe35d30aebaebbee 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a19616d9 0x38d70ae585d659) (.pair 0xd35c278df6d74d9 0x35ae69a179a599) (.pair 0xbb59a279a592399 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baefae585d 0x35d6b9a181c599) (.pair 0xe35c34c2b9aa9a5 0x35ae68637db5d9) (.pair 0xbb59a279a592359 0x35d75ae689e699))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae8920719 0x35ae37db5d3359) (.pair 0xbb599f6d748d259 0x35d78d74c2a9a2))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a1759559) (.pair 0xd35c2685c614459 0x35b289208df6db) (.pair 0xbb59a1759551359 0x35d6b961759559))
    (.mk (.pair 0xe35c2faea9a0719 0x35d6baa68637db) (.pair 0xe35c30c30d30aa6 0x35ae685c5d33d9) (.pair 0xc75a619616d74d9 0x35e35c2b9a5860))
    (.mk (.pair 0xe35c2689e696499 0x35d70ae5861965) (.pair 0xe35d30aa689e699 0x35ae171e696499) (.pair 0xbb599c5d238a199 0x35d75be6ae78df))
    (.mk (.pair 0xe35c2b85c71e699 0x38d70aefae8920) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a585e699))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xcb5aa689e696499 0x35e35c34c2b9a2))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b9a279a) (.pair 0xe35d30ae685c75b 0x35ae37db5d3259) (.pair 0xbb59a279a592319 0x35d75df5beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a279a599 0x38d70aea9a1820) (.pair 0xd35c2ca2471c820 0x35b269a6a2481c) (.pair 0xcf5ae77237d76db 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a18df6d9) (.pair 0xe35c34c2da65860 0x35ae685c614419) (.pair 0xcb5aa689e696499 0x35d75ae69a6aaa))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baa9a2) (.pair 0xe35d30ae685d659 0x35baa9a279a599) (.pair 0xdf5beb9e37db5d9 0x35d78d709e08e0))
    (.mk (.pair 0xe35c2b9a6aa681c 0x38d709e37db5d9) (.pair 0xd35c2689c79a599 0x35ae685c5d33d9) (.pair 0xbb59a1718510319 0x35d6b86689e699))
    (.mk (.pair 0xe35c2fae68df6d9 0x35d6b9a171e699) (.pair 0xe35c30d30beb961 0x35ae685b5d32d9) (.pair 0xc75a6186585c5d9 0x35e35c2fae6aaa))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a37db) (.pair 0xe35d309a585c820 0x35ae18df6d7459) (.pair 0xbb599c61440c219 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b961759559 0x38d70ae681c820) (.pair 0xd35c29961759559 0x35baa9a1718519) (.pair 0xbb59a171648e299 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2b9a37db5d9 0x35d6b9a279a599) (.pair 0xd35c30aa689c79b 0x35ae67db5d3299) (.pair 0xdf5beb9e37db5d9 0x35e35d30aa689e))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2bbeb9a5) (.pair 0xe35d30beb9a1759 0x35ae585d655459) (.pair 0xbb59a175954d459 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae696171b) (.pair 0xd35c278618637db 0x35be6ae78df6db) (.pair 0xc35a2481c5d2399 0x35d6c9a8920719))
    (.mk (.pair 0xe35c2bbeba24820 0x35d6b9a0718519) (.pair 0xe35c34c26861965 0x35ae696179a599) (.pair 0xbf59e37db5d33d9 0x35df5beb9e37db))
    (.mk (.pair 0xe35c2a9a585c820 0x38d70d30ae689e) (.pair 0xe35d30ae689e699 0x35ae37db5d32d9) (.pair 0xbb599d65544d319 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa685e699 0x38d709a78df6db) (.pair 0xd35c2685c614419 0x35b28920718519) (.pair 0xbb59a161440c219 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae181c6db 0x35d6b9a69a6aa9) (.pair 0xdb5c30caeaa689e 0x35ae685c81c599) (.pair 0xbb59a185d655459 0x35e35c278237db))
    (.mk (.pair 0xe35c278df6d7459 0x36d72baa9a5860) (.pair 0xe35d309a1759559 0x35ae17db5d3399) (.pair 0xbb599e69648d219 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70beb9aa9a5) (.pair 0xd35c2681c614419 0x35baa9a585b5d9) (.pair 0xbb59a171748e299 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a071c820 0x35d6b86585c5d9) (.pair 0xd35c30aa19a279a 0x35b69961759559) (.pair 0xc75a6585b5d33d9 0x35db5caeaa68a0))
    (.mk (.pair 0xe35c2681c612459 0x38d74c2a9a279a) (.pair 0xe35d30aefae685d 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585c6db 0x38d70ae18df6db) (.pair 0xd35c278df6d74d9 0x35b26a2481c619) (.pair 0xbb59a17174cf2d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baeda6585d 0x35d6b9e37db5d9) (.pair 0xe35c34c2b89b79b 0x35ae68619616d9) (.pair 0xbb59a171748e299 0x35d75ae689e699))
    (.mk (.pair 0xe35c26961759559 0x35d70c2baa681c) (.pair 0xe35d30aea9a1965 0x35ae37db5d3359) (.pair 0xbb59a279a592319 0x35d78d70c34c2f))
    (.mk (.pair 0xe35c2b9e37d76db 0x38d7099c89e699) (.pair 0xdb5caeaa689e699 0x35ae685e696499) (.pair 0xbb59a15d2389159 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae6aa6860 0x35d6baa685c619) (.pair 0xdb5c30c32baa9a2 0x35ae685c614419) (.pair 0xc75a61961717599 0x35e35c2b9a8920))
    (.mk (.pair 0xe35c2685c6133d9 0x36d72baa9a2820) (.pair 0xe35d30aa689e699 0x35ae58678df6db) (.pair 0xbb599c5d238a199 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b86279a599 0x38d70aeda65860) (.pair 0xd35c2681c614419 0x35baa9a279a599) (.pair 0xcf5ae78df6d7459 0x35d6b9a689e699))
    (.mk (.pair 0xe35c2da6586071b 0x35d6b85d655459) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xd35b28920716499 0x35e35c30d30aea))
    (.mk (.pair 0xe35c26720717499 0x38d74c2b9a1965) (.pair 0xe35d30b6996175b 0x35ae37db5d3319) (.pair 0xbb599c61440c219 0x35d75e35c2da65)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759599 0x38d70ae6a24820) (.pair 0xd35c29961759559 0x35b269a8920719) (.pair 0xc35a2471c81c599 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2bae69616d9 0x35d6b9a585c820) (.pair 0xe35c34c2baefaea 0x35ae69a279a599) (.pair 0xbb59a1759551359 0x35d75ae8920719))
    (.mk (.pair 0xe35c269617174d9 0x38d70c34c2baaa) (.pair 0xe35d30ae68637db 0x35ae37db5d3299) (.pair 0xcb5aa689e692599 0x35d78d70b69965))
    (.mk (.pair 0xe35c2b9a892071b 0x38d709e18df6db) (.pair 0xd35c29961759559 0x35beb9e37db5d9) (.pair 0xbb59a15d238a199 0x35d6b8607174d9))
    (.mk (.pair 0xe35c2fae685c820 0x35d6ba2481c619) (.pair 0xe35c30d30ae8920 0x35ae685d655459) (.pair 0xbf59e18637db5d9 0x35e35c2da65965))
    (.mk (.pair 0xe35c278637d76db 0x35d70ae69aa9a5) (.pair 0xe35d309a37db5d9 0x35ae181c5d3399) (.pair 0xbb599c5d2389159 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70b69961965) (.pair 0xd35c2681c612399 0x37cefae78df6db) (.pair 0xbb59a17174cf319 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a1865860 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae685d655459) (.pair 0xcb5aa689e692599 0x35e35d30bebaaa))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2faea9a5) (.pair 0xe35d30bebaa6965 0x35ae37db5d3319) (.pair 0xbb599c5d33cb1d9 0x35d75d75d75e38)))


def lookupPot7 (u : Nat) : Nat :=
  lookupTree729
    (sel9 pot7Sub0 pot7Sub1 pot7Sub2 pot7Sub3 pot7Sub4 pot7Sub5 pot7Sub6 pot7Sub7 pot7Sub8 (u / 729))
    (u % 729)


def inv7Ge2 : List (Nat × Nat) := [(2, 4921), (3, 12302), (4, 6151), (5, 12917), (6, 16300), (7, 8150), (8, 4075), (9, 11879), (10, 15781), (11, 17732), (12, 8866), (13, 4433)]


def checkPot7Unit (x src : Nat) : Bool :=
  checkOneUnitGen 7 2 9 4 6561 19683 9842 inv7Ge2 lookupPot7 x src


end Collatz.MultiLagOrderedCoverage
