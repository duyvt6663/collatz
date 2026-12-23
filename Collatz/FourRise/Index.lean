import Collatz.FourRise.Search
import Collatz.FourRise.Join
import Collatz.FourRise.Replay

/-!
# Validation of the finite directory and carry on the lookup

If x is a possible input and f the number of even steps through two
falls, the left index is computed from (⌊x / 2^f⌋ + C) modulo 2^k.
With f ≥ 2, choosing r ≥ N−2 gives at most a single carry, including
the wrap from the last directory slot to zero.
-/
namespace Collatz.FourRise

variable {t : Data} {N B k P r C X Z W f : ℕ}

theorem checkInv_sound (h : checkInv t P k = true) :
    Inverses P k (t.get P) := by
  constructor
  · intro i _
    unfold Data.get
    rw [show Nat.shiftLeft 1 P = 2^P by change 1 <<< P = _; rw [Nat.shiftLeft_eq, Nat.one_mul]]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  intro i hi
  unfold checkInv at h
  have tt := every_at h hi
  have hh := Nat.eq_of_beq_eq_true tt
  change 3^i * t.get P i % (1 <<< P) = 1 <<< i at hh
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul] at hh
  unfold Nat.ModEq
  exact ((congrArg (· % 2^P) hh).symm.trans (Nat.mod_mod _ _)).symm

private theorem sPow (i : ℕ) : Nat.shiftLeft 1 i = 2^i := by
  change 1 <<< i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem checkKeys_sound (h : checkKeys t P k r = true)
    (hc : Key k (t.get P) C) : checkKey t k r (2^(k-r)) C = true := by
  simp only [checkKeys, valB_eq, sPow, Bool.and_eq_true] at h
  rcases hc with rfl | ⟨b,e,hb,hk,he,hle,rfl⟩
  · exact h.1
  have ht := every_at h.2 (i := b-3) (by change b-3 < k-3; omega)
  rw [show Nat.add (b-3) 3 = b from Nat.sub_add_cancel hb] at ht
  have hz := every_at ht (i := e-1) (by change e-1 < k-b; omega)
  rw [show Nat.add (e-1) 1 = e from Nat.sub_add_cancel he] at hz
  exact hz

private theorem carry {a y : ℕ} (hy : y < 2^r) :
    (a+y)/2^r = a/2^r ∨ (a+y)/2^r = a/2^r+1 := by
  have hd := Nat.mod_add_div a (2^r)
  have hr := Nat.mod_lt a (Nat.pow_pos (show 0 < (2:ℕ) by decide) (n := r))
  have hlo : a/2^r ≤ (a+y)/2^r := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hhi : (a+y)/2^r < a/2^r+2 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_two]
    omega
  omega

theorem lookup (h : checkKeys t P k r = true) (hc : Key k (t.get P) C)
    (hr : r ≤ k) {x : ℕ} (hx : x < 2^N) (hs : N ≤ r+f)
    (hj : x + 2^f*C ≡ Z+2^f*W [MOD 2^f*2^k]) :
    t.contains k (((Z >>> f) + W) >>> r &&& (2^(k-r)-1)) C = true := by
  have key := checkKeys_sound h hc
  simp only [checkKey, valB_eq, Bool.and_eq_true] at key
  have hlow : x/2^f < 2^r := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← pow_add]
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) hs)
  have hl : (Z/2^f+W) % 2^k = (C+x/2^f) % 2^k := by
    have hh := congrArg (fun v => v / 2^f) (show _ % (2^f * 2^k) = _ from hj.symm)
    simp only [Nat.mod_mul_right_div_self,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (show 0 < (2:ℕ) by decide))] at hh
    rw [Nat.add_comm C]
    exact hh
  have he : ((Z / 2^f + W) / 2^r) % 2^(k-r) =
      ((C+x/2^f) / 2^r) % 2^(k-r) := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (C+x/2^f),
        ← pow_add, Nat.add_sub_of_le hr, hl]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, he]
  have hc' : C/2^r < 2^(k-r) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← pow_add, Nat.sub_add_cancel hr]
    exact hc.bound
  rcases carry (a := C) hlow with hn | hn
  · rw [hn, Nat.mod_eq_of_lt hc']
    have hh := key.1
    change t.contains k (C >>> r) C = true at hh
    rwa [Nat.shiftRight_eq_div_pow] at hh
  rw [hn]
  have hh := key.2
  change t.contains k ((C >>> r + 1) % 2^(k-r)) C = true at hh
  rwa [Nat.shiftRight_eq_div_pow] at hh

end Collatz.FourRise
