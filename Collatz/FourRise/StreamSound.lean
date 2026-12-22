import Collatz.FourRise.Stream
import Collatz.FourRise.Verify

/-!
# Correctness of windowed evaluation

For an actual input x, the high part of ⌊Z/2^f⌋+W is the high part of C,
possibly with one carry. Adding the high parts separately loses at most
one unit. The evaluator compensates by adding one and checking a table
that contains C at its own index and the next two circular indices.
-/
namespace Collatz.FourRise.Stream

variable {t : Table} {k r P i C Z W N B x f : ℕ}

theorem inv_sound (ok : inverses t P k = true) : Inverses P k t.get := by
  have oi (j : ℕ) (hj : j < k) := every_at ok hj
  constructor
  · intro j hj
    have h := (Bool.and_eq_true _ _).mp (oi j hj)
    exact of_decide_eq_true h.1
  · intro j hj
    have h := (Bool.and_eq_true _ _).mp (oi j hj)
    have he : 3^j * t.get j % 2^P = 2^j := eq_of_beq h.2
    unfold Nat.ModEq
    exact ((congrArg (· % 2^P) he).symm.trans (Nat.mod_mod _ _)).symm

theorem indexed_of_keys (ok : keys t k r = true) (hc : Key k t.get C) :
    indexed t r (2^(k-r)) C = true := by
  simp only [keys, Bool.and_eq_true] at ok
  rcases hc with rfl | ⟨b,e,hb,hk,he,hle,rfl⟩
  · exact ok.1
  have hj := every_at ok.2 (i := b-3) (by omega)
  rw [Nat.sub_add_cancel hb] at hj
  have hi := every_at hj (i := e-1) (by omega)
  rw [Nat.sub_add_cancel he] at hi
  exact hi

theorem sweep_at {test : ℕ → ℕ → Bool} {v mask word n j start : ℕ}
    (h : sweep test v mask n word start = true) (hj : j < n) :
    test (((word >>> j) + v) &&& mask) (start+j) = true := by
  induction n generalizing word start j with
  | zero => omega
  | succ n ih =>
    simp only [sweep, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have hi := ih h.2 (j := j) (by omega)
      rw [← Nat.shiftRight_add, Nat.add_comm 1 j,
        show start+1+j = start+(j+1) by omega] at hi
      exact hi

/-- Reading the short word gives the same slot as reading the original integer. -/
private theorem word_mod {z j w : ℕ} (h : j+w ≤ 62) :
    ((z % 2^62) >>> j) % 2^w = (z >>> j) % 2^w := by
  have hd : 2^j*2^w ∣ 2^62 := by rw [← pow_add]; exact Nat.pow_dvd_pow 2 h
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self z,
    Nat.mod_mod_of_dvd _ hd]

def slot (r w Z W f : ℕ) :=
  ((Z >>> (f+r)) + ((W >>> r)+1)) % 2^w

theorem pieces_at {test : ℕ → ℕ → Bool} {w start n j : ℕ} (hw : w < 62)
    (h : pieces test r w Z W start n = true) (hj : j < n) :
    test (slot r w Z W (start+j)) (start+j) = true := by
  let d := 62-w
  have hd : 0 < d := by unfold d; omega
  let a := j/d
  let m := j%d
  have hm : m < d := Nat.mod_lt j hd
  have ha : m+a*d = j := by unfold m a; rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have hi : a < (n+d-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.succ_mul]
    omega
  have hr : m < min d (n-a*d) := by omega
  simp only [pieces] at h
  have eh := every_at h (i := a) hi
  have hp := sweep_at eh hr
  unfold d at ha hm
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod, word_mod (j := m) (by omega),
      Nat.mod_mod, ← Nat.add_mod, ← Nat.shiftRight_add,
      show start+a*(62-w)+m = start+j by omega,
      show start+a*(62-w)+r+m = start+j+r by omega] at hp
  exact hp

private theorem divided_add {a b : ℕ} :
    (a+b)/2^r = a/2^r + b/2^r ∨ (a+b)/2^r = a/2^r + b/2^r + 1 := by
  have hp : 0 < 2^r := Nat.pow_pos (by decide)
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  have hs : (a%2^r+b%2^r)/2^r < 2 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.two_mul]
    omega
  have hh : (a+b)/2^r = (a%2^r+b%2^r)/2^r + (a/2^r+b/2^r) := by
    rw [← Nat.add_mul_div_left _ _ hp, Nat.mul_add]
    congr 1
    have h₁ := Nat.mod_add_div a (2^r)
    have h₂ := Nat.mod_add_div b (2^r)
    omega
  generalize (a%2^r+b%2^r)/2^r = z at hh hs
  rcases (show z = 0 ∨ z = 1 by omega) with h|h
  · left
    rw [hh, h, Nat.zero_add]
  · right
    rw [hh, h, Nat.add_comm 1]

/-- The complete table check covers the slot read by the sliding word. -/
theorem contained (ok : keys t k r = true) (hc : Key k t.get C)
    (hr : r ≤ k) (hx : x < 2^N) (hs : N ≤ r+f)
    (hj : x + 2^f*C ≡ Z+2^f*W [MOD 2^f*2^k]) :
    t.has (slot r (k-r) Z W f) C = true := by
  have hm : 0 < 2^f := Nat.pow_pos (by decide)
  have hi := indexed_of_keys ok hc
  simp only [indexed, Bool.and_eq_true, Nat.shiftRight_eq_div_pow] at hi
  have hl : (Z/2^f+W)%2^k = (C+x/2^f)%2^k := by
    have hh := congrArg (fun a => a / 2^f) (show _ % (2^f * 2^k) = _ from hj.symm)
    simp only [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hm] at hh
    rw [Nat.add_comm C]
    exact hh
  have he : ((Z/2^f+W)/2^r)%2^(k-r) = ((C+x/2^f)/2^r)%2^(k-r) := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (C+x/2^f),
        ← pow_add, Nat.add_sub_of_le hr, hl]
  have hlow : x/2^f < 2^r := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [← pow_add]
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) hs)
  have hkey : C/2^r < 2^(k-r) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← pow_add, Nat.sub_add_cancel hr]
    exact hc.bound
  have hv : (Z/2^f/2^r+(W/2^r+1)) = (Z/2^f+W)/2^r ∨
      (Z/2^f/2^r+(W/2^r+1)) = (Z/2^f+W)/2^r + 1 := by
    have h := divided_add (a := Z/2^f) (b := W) (r := r)
    omega
  have hy := divided_add (a := C) (b := x/2^f) (r := r)
  rw [Nat.div_eq_of_lt hlow, Nat.add_zero] at hy
  rw [slot, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
  rcases hv with h|h <;> rw [h]
  · rw [he]
    rcases hy with h'|h' <;> rw [h']
    · rw [Nat.mod_eq_of_lt hkey]
      exact hi.1.1
    · exact hi.1.2
  · rw [← Nat.mod_add_mod, he, Nat.mod_add_mod]
    rcases hy with h'|h' <;> rw [h']
    · exact hi.1.2
    · exact hi.2

theorem testSlot_sound {M bound i : ℕ} (h : t.has i C = true)
    (ht : testSlot t B bound M Z W i f = true) :
    visit B bound M Z W f C = true := by
  simp only [Table.has, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  simp only [testSlot, h.1, Bool.not_true, Bool.false_or, List.all_eq_true] at ht
  obtain ⟨c,hc,rfl⟩ := h.2
  exact ht c hc

/-- A successful check suffices for all odd inputs below the cutoff.
The Boolean premise remains explicit until evaluated in the kernel. -/
theorem check_sound (ok : check t N B r = true) : Cap N B := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hlt,hr,hw,hspan⟩,hi₁⟩,hi₂⟩,hrows⟩ := ok
  intro x ho hx
  obtain ⟨l, b₁, ho₂⟩ := block ho
  obtain ⟨d, b₂, ho₃⟩ := block ho₂
  obtain ⟨e, b₃, ho₄⟩ := block ho₃
  obtain ⟨h, b₄, _⟩ := block ho₄
  let a := rise x
  let c := rise (next x)
  let p := rise (next (next x))
  let q := rise (next (next (next x)))
  let k := B+2
  let P := N+k
  have hk : k ≤ P := Nat.le_add_left _ _
  have hn := hlt.le
  have tab := inv_sound hi₁
  have haN : a ≤ N := by
    have ha : 2^a ≤ x+1 := Nat.le_of_dvd (by omega) b₁.div
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (ha.trans hx)
  have ha : a < k := haN.trans_lt hlt
  have ha₁ : 1 ≤ a := b₁.up
  simp only [rows] at hrows
  have oa := every_at hrows (i := a-1) (by omega)
  rw [Nat.sub_add_cancel ha₁] at oa
  simp only [first, Bool.and_eq_true] at oa
  by_cases h₁ : N ≤ a+l
  · rw [tab.endOne hk hn hx b₁ ha h₁]
    exact replay_sound oa.1
  have ol := every_at oa.2 (i := l-1) (by have := b₁.down; omega)
  rw [Nat.sub_add_cancel b₁.down] at ol
  have shift (z j : ℕ) : z <<< j = 2^j*z := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  simp only [fall, Bool.and_eq_true, shift] at ol
  by_cases h₂ : N ≤ a+l+c
  · have he := tab.endLow hk hn hx b₁ b₂ ha h₂
    rw [he]
    exact replay_sound ol.1
  have oc := every_at ol.2 (i := c-1)
    (by have : 0 < c := b₂.up; omega)
  rw [Nat.sub_add_cancel (show 1 ≤ c from b₂.up)] at oc
  simp only [second, Bool.and_eq_true, shift] at oc
  have hsk : a+c < k := by unfold k; omega
  by_cases h₃ : N ≤ a+c+(l+d)
  · have he := tab.endBase hk hn hx b₁ b₂ hsk h₃
    rw [he]
    exact replay_sound oc.1
  have ofall := pieces_at hspan oc.2 (j := d-1)
    (by have := b₂.down; omega)
  rw [show l+1+(d-1) = l+d by have := b₂.down; omega] at ofall
  by_cases enough : steps 4 x ≤ B
  · exact enough
  have many : k ≤ a+c+p+q+1 := by
    change ¬ a+(c+(p+(q+0))) ≤ B at enough
    unfold k
    omega
  obtain ⟨C, hc, hj⟩ := tab.join (N := N) (by omega) b₁ b₂ b₃ b₄ hsk (by omega) many
  have hs : N ≤ r+(l+d) := by have := b₁.down; have := b₂.down; omega
  have hci := contained hi₂ hc hr hx hs hj
  exact visit_sound (testSlot_sound hci ofall) hc.bound hn hx hj
end Collatz.FourRise.Stream
