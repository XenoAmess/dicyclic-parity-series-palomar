module

public import Std

@[expose] public section
section -- Bounds

/-!
Positive series truncated at L = 7. All summands are computed by the
Lean kernel, with no input tables. The coordinates j and J are shifted
up by 7. The outer sum uses p = j + J and l = a + b where a, b are
flag gaps, so its signed displacement is p − 14 − s − e.

Write P(n) = odd(n) / 2^tri(n). Each flag weight has common denominator
W. Each kernel summand has denominator K. This is checked in weight_exact,
summand_exact and tail_exact. The four certificates compare integers after
clearing the common scale W²K. The analytic majorant on the omitted tails
and the identification with the group probabilities are separate steps.
-/

namespace Dicyclic.Bounds

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

def sigma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sigma n f + f n

def odd : Nat → Nat
  | 0 => 1
  | n+1 => odd n * (2^(n+1)-1)

def tri (n : Nat) := n*(n+1)/2

/-- Number of binary r by c matrices spanning a fixed nonzero vector.
The r = 0 row is a dummy value multiplied by zero. Expose the first
column, separating zero, the specified vector, and all other choices.
The last case lifts every remaining column in two ways. -/
def hit : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => hit (r+1) c + 2^((r+1)*c) + (2^(r+1)-2)*2^c*hit r c
termination_by structural _ c => c

def W := 2^112 * odd 14
def K := 2^1500 * odd 23 * odd 23
def scale := W * W * K

def exponent (s e j a : Nat) : Nat :=
  let x := j - a
  (x*x + j*j + 84 + 14*s + 7*e) - (13+s)*x - (13+s+e)*j

def weight (s e j a : Nat) : Nat :=
  2^(112 + tri a - exponent s e j a) * (odd 14 / odd a)

/-- Group flag pairs by p and l, reconstructing J = p − j, b = l − a. -/
def mass (s e p l : Nat) : Nat :=
  sigma (p+1) fun j =>
    if j ≤ 14 ∧ p-j ≤ 14 then
      sigma (l+1) fun a =>
        if a ≤ j ∧ l-a ≤ p-j then weight s e j a * weight s e (p-j) (l-a) else 0
    else 0

def summand (s e p l t : Nat) (top : Bool) : Nat :=
  let h := t + (p - (14+s+e))
  let k := t + (14+s+e-p)
  let r := k+l
  let c := h+e
  let q := 2^(r*c)
  let b := if top then q + (2^k-1)*hit r c else 2^k*q
  (odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))

def subtotal (s e p : Nat) (top : Bool) : Nat :=
  sigma (p+1) fun l => mass s e p l * sigma 8 (fun t => summand s e p l t top)

def truncated (s e : Nat) (top : Bool) := sigma 29 (fun p => subtotal s e p top)

def tail := 512 * (432 * (scale / 2^56) + 81 * (scale / 2^64))

def bracket (s e target : Nat) : Prop :=
  target * (truncated s e false + tail) < truncated s e true * 10^12 ∧
  (truncated s e true + tail) * 10^12 < (target+1) * truncated s e false


/-- Every odd denominator product divides its larger counterpart. -/
theorem odd_div {a n : Nat} (h : a ≤ n) : odd n / odd a * odd a = odd n := by
  apply Nat.div_mul_cancel
  induction n with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Nat.dvd_refl _
  | succ n ih =>
    by_cases he : a = n+1
    · subst a
      exact Nat.dvd_refl _
    · rw [odd]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n

private theorem checked {n i : Nat} {f : Nat → Bool} (h : allBelow n f = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases eq : i = n
    · subst i
      exact h.2
    · exact ih h.1 (by omega)

def signed (s e j a : Nat) : Int :=
  let y := (j:Int)-7
  let x := y-a
  x*(x+1-s) + y*(y+1-e-s)

private theorem offsets :
    allBelow 2 (fun s => allBelow 2 (fun e => allBelow 15 (fun j => allBelow (j+1)
      (fun a => decide ((exponent s e j a : Int) = signed s e j a ∧
        exponent s e j a ≤ 112))))) = true := by decide +kernel

/-- Shifted natural coordinates encode exactly the signed exponent. -/
theorem exponent_correct {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    (exponent s e j a : Int) = signed s e j a ∧ exponent s e j a ≤ 112 := by
  have h := checked (i := s) offsets (by omega)
  have h' := checked (i := e) h (by omega)
  have h'' := checked (i := j) h' (by omega)
  exact of_decide_eq_true (checked (i := a) h'' (by omega))

theorem weight_exact {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    weight s e j a * 2^(exponent s e j a) * odd a = W * 2^(tri a) := by
  have h := (exponent_correct hs he hj ha).2
  have hd := odd_div (Nat.le_trans ha hj)
  have hp := Nat.pow_sub_mul_pow 2 (show exponent s e j a ≤ 112 + tri a by omega)
  unfold weight W
  rw [Nat.mul_right_comm _ (odd 14 / odd a), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

theorem kernel_exact {h k r c b : Nat} (hh : h ≤ 21) (hk : k ≤ 23)
    (hr : r ≤ 51) (hc : c ≤ 22) (ht : h ≤ 7 ∨ k ≤ 7) :
    ((odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))) *
      2^(h*k+k+r*c) * odd h * odd k = K * b * 2^(tri h) * 2^(tri k) := by
  have hrc := Nat.mul_le_mul hr hc
  have hhk : h*k ≤ 161 := by
    rcases ht with ht | ht
    · exact Nat.mul_le_mul ht hk
    · have := Nat.mul_le_mul hh ht
      omega
  have hp := Nat.pow_sub_mul_pow 2
    (show h*k+k+r*c ≤ 1500 + tri h + tri k by omega)
  have hd := odd_div (show h ≤ 23 by omega)
  have hd' := odd_div hk
  rw [Nat.mul_assoc _ (2^(1500 + tri h + tri k - (h*k+k+r*c))) _, hp, Nat.pow_add,
      Nat.pow_add]
  unfold K
  calc
    _ = (odd 23 / odd h * odd h) * (odd 23 / odd k * odd k) * b *
        2^1500 * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [hd, hd']; ac_rfl

theorem bounds {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    h ≤ 21 ∧ k ≤ 23 ∧ k+l ≤ 51 ∧ h+e ≤ 22 ∧ (h ≤ 7 ∨ k ≤ 7) := by
  omega

theorem tail_exact :
    tail * 2^64 = 512 * (432 * 2^8 + 81) * scale ∧ 0 < scale := by decide +kernel

theorem summand_exact {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) (top : Bool) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    let r := k+l
    let c := h+e
    let q := 2^(r*c)
    let b := if top then q + (2^k-1)*hit r c else 2^k*q
    summand s e p l t top * 2^(h*k+k+r*c) * odd h * odd k =
      K * b * 2^(tri h) * 2^(tri k) := by
  obtain ⟨hh, hk, hr, hc, hm⟩ := bounds hs he hp hl ht
  exact kernel_exact hh hk hr hc hm

/-- Window for an arbitrary rational ratio a/b in units of 10⁻¹². -/
def window (target a b : Nat) :=
  target * b < a * 10^12 ∧ a * 10^12 < (target+1) * b

/-- Arbitrary rational tail increments bounded by the proposed majorant.
This is a conditional arithmetic implication only. -/
theorem enclosure {s e target : Nat} (valid : bracket s e target)
    (a b d : Nat) (hd : 0 < d) (ha : a ≤ tail*d) (hb : b ≤ tail*d) :
    window target (truncated s e true*d + a) (truncated s e false*d + b) := by
  obtain ⟨lo, hi⟩ := valid
  have l := Nat.mul_lt_mul_of_pos_right lo hd
  have u := Nat.mul_lt_mul_of_pos_right hi hd
  constructor
  · calc
      _ ≤ target * (truncated s e false*d + tail*d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)
      _ = target * (truncated s e false + tail) * d := by rw [← Nat.add_mul, Nat.mul_assoc]
      _ < _ := l
      _ = truncated s e true*d * 10^12 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc
      _ ≤ (truncated s e true*d + tail*d) * 10^12 :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left ha _)
      _ = (truncated s e true + tail) * 10^12 * d := by rw [← Nat.add_mul]; ac_rfl
      _ < _ := u
      _ = (target+1) * (truncated s e false*d) := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem separated {x y a b c d : Nat} (h : window x a b) (g : window y c d)
    (hxy : y < x) : c*b < a*d := by
  have hb : 0 < b := by
    have h' := h.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  have hd : 0 < d := by
    have h' := g.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := 10^12)
  calc
    _ = c*10^12*b := by ac_rfl
    _ < (y+1)*d*b := Nat.mul_lt_mul_of_pos_right g.2 hb
    _ ≤ x*d*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxy)
    _ = x*b*d := by ac_rfl
    _ < a*10^12*d := Nat.mul_lt_mul_of_pos_right h.1 hd
    _ = _ := by ac_rfl

theorem even_zero : bracket 0 0 641282638668 := by unfold bracket; decide +kernel
theorem odd_zero : bracket 1 0 640855225347 := by unfold bracket; decide +kernel
theorem even_nonzero : bracket 0 1 644055151948 := by unfold bracket; decide +kernel
theorem odd_nonzero : bracket 1 1 644055151948 := by unfold bracket; decide +kernel

/-- The two zero-square truncations stay strictly separated for all
rational perturbations in the allowed error ranges. -/
theorem parity_gap (a b c d m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (ha : a ≤ tail*m) (hb : b ≤ tail*m) (hc : c ≤ tail*n) (hd : d ≤ tail*n) :
    (truncated 1 0 true*n + c) * (truncated 0 0 false*m + b) <
      (truncated 0 0 true*m + a) * (truncated 1 0 false*n + d) :=
  separated (enclosure even_zero a b m hm ha hb) (enclosure odd_zero c d n hn hc hd)
    (by decide)

end Dicyclic.Bounds

end
section -- MixedBase

/-! Positive series with m = 2d. The offset coordinates are shifted up by six.
The two flag sums p and v range from 0 to 24. For each pair of sums the
intersection variables h and k are determined by t = min(h,k).
All comparisons use integer arithmetic in the kernel. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 24000

def power (d : Nat) := 380 + (2*d+19)*(2*d+32)
def amplitude (d : Nat) := 2^84 * odd (d+12)
def common (d : Nat) := 2^(power d) * odd 19 * odd 19
def scaleD (d : Nat) := amplitude d * amplitude d * common d

def energy (s i : Nat) := i*i + 30 + 6*s - (11+s)*i

def wt (s d i j : Nat) : Nat :=
  let a := d+j-i
  2^(84 + tri a - (energy s i + energy s j)) * (odd (d+12) / odd a)

def block (s d p v : Nat) : Nat :=
  sigma (p+1) fun i =>
    if i ≤ 12 ∧ p-i ≤ 12 then
      sigma (v+1) fun j =>
        if j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) then
          wt s d i j * wt s d (p-i) (v-j) else 0
    else 0

def term (s d p v t : Nat) (top : Bool) : Nat :=
  let h := t + (v - (12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  let a := (odd 19 / odd h) * (odd 19 / odd k)
  if top then
    a * (2^(r*c)+(2^k-1)*hit r c) * 2^(power d+tri h+tri k-(h*k+k+r*c))
  else a * 2^(power d+tri h+tri k-h*k)

def series (s d : Nat) (top : Bool) :=
  sigma 25 fun p => sigma 25 fun v =>
    block s d p v * sigma 7 (fun t => term s d p v t top)

def errorD (d : Nat) :=
  512 * (432 * (scaleD d / 2^42) + 81 * (scaleD d / 2^49))

def gap (d : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  10^6 * (c*b) + 17 * (b*f) < 10^6 * (a*f)

end Dicyclic.Mixed

end
section -- MixedScale

/-! Identify the unsigned terms of the even-multiplicity certificate.
No bound on d is needed for clearing denominators. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds

theorem energy_exact {s i : Nat} (hs : s ≤ 1) (hi : i ≤ 12) :
    (energy s i : Int) = ((i:Int)-6)*(i-6+1-s) ∧ energy s i ≤ 42 := by
  have h : ∀ s : Fin 2, ∀ i : Fin 13, (energy s.val i.val : Int) =
      ((i.val:Int)-6)*((i.val:Int)-6+1-s.val) ∧ energy s.val i.val ≤ 42 := by
    decide +kernel
  exact h ⟨s,by omega⟩ ⟨i,by omega⟩

theorem wt_exact {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) :
    wt s d i j * 2^(energy s i + energy s j) * odd (d+j-i) =
    amplitude d * 2^(tri (d+j-i)) := by
  have h1 := (energy_exact hs hi).2
  have h2 := (energy_exact hs hj).2
  have hd := odd_div (show d+j-i ≤ d+12 by omega)
  have hp := Nat.pow_sub_mul_pow 2
    (show energy s i + energy s j ≤ 84 + tri (d+j-i) by omega)
  unfold wt amplitude
  rw [Nat.mul_right_comm _ (odd (d+12) / odd (d+j-i)), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

/-- The numerator and denominator terms differ by the matrix factor. -/
theorem clear (d h k a b : Nat) (hh : h ≤ 19) (hk : k ≤ 19)
    (ha : a ≤ power d) :
    ((odd 19 / odd h)*(odd 19 / odd k)*b*2^(power d+tri h+tri k-a)) *
      2^a * odd h * odd k = common d * b * 2^(tri h) * 2^(tri k) := by
  unfold common
  generalize power d = L at *
  have hp := Nat.pow_sub_mul_pow 2 (show a ≤ L+tri h+tri k by omega)
  rw [Nat.mul_assoc _ (2^(L+tri h+tri k-a)) _, hp, Nat.pow_add, Nat.pow_add]
  calc
    _ = (odd 19 / odd h * odd h) * (odd 19 / odd k * odd k) * b *
        2^(L) * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [odd_div hh, odd_div hk]; ac_rfl

theorem dimensions {s d i j u v t : Nat} (hs : s ≤ 1) (hj : j ≤ 12)
    (hv : v ≤ 12) (ht : t ≤ 6) (hi : i ≤ d+j) (hu : u ≤ d+v) :
    let h := t + (j+v-(12+s))
    let k := t + (12+s-(j+v))
    h ≤ 19 ∧ k ≤ 19 ∧ (h+2*d+12+s-(i+u)) = k+(d+j-i)+(d+v-u) := by
  omega

theorem evaluated {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24) (ht : t ≤ 6) :
    let h := t + (v-(12+s))
    let k := t + (12+s-v)
    let c := h+2*d
    let r := c+12+s-p
    term s d p v t true * 2^(h*k+k+r*c) * odd h * odd k =
      common d * (2^(r*c)+(2^k-1)*hit r c) * 2^(tri h) * 2^(tri k) ∧
    term s d p v t false * 2^(h*k) * odd h * odd k =
      common d * 2^(tri h) * 2^(tri k) := by
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  have hh : h ≤ 19 := by unfold h; omega
  have hk : k ≤ 19 := by unfold k; omega
  have rc := Nat.mul_le_mul (show r ≤ 2*d+32 by unfold r c; omega)
      (show c ≤ 2*d+19 by unfold c; omega)
  rw [Nat.mul_comm (2*d+32) (2*d+19)] at rc
  have small := Nat.mul_le_mul hh hk
  have large : h*k+k+r*c ≤ power d := by unfold power; omega
  constructor
  · exact clear d h k _ _ hh hk large
  · have eq := clear d h k (h*k) 1 hh hk (by omega)
    simp only [Nat.mul_one] at eq
    exact eq

theorem tail_scaled (d : Nat) :
    errorD d * 2^49 = 512 * (432 * 2^7 + 81) * scaleD d := by
  have dv (n : Nat) (hn : n ≤ 84) : scaleD d / 2^n * 2^n = scaleD d := by
    apply Nat.div_mul_cancel
    unfold scaleD amplitude
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hn)
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_trans (Nat.dvd_mul_right _ _)
        (Nat.dvd_mul_right _ _)))
  have h := dv 42 (by decide)
  have g := dv 49 (by decide)
  unfold errorD
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc 81, g, Nat.mul_assoc 432,
      show (2:Nat)^49 = 2^42 * 2^7 by decide, ← Nat.mul_assoc (scaleD d / 2^42), h]
  rw [Nat.mul_assoc 512, Nat.add_mul, Nat.mul_assoc 432, Nat.mul_comm (2^7)]
end Dicyclic.Mixed

end
section -- Tails

/-!
Rational truncations for the positive series of §6. The partial sums use
symmetric lists for the four signed coordinates and a nonnegative list for
the last one. Bounds on *every* larger box give bounds on the sum represented
by its lower cut, without needing a library of real analysis.
-/
namespace Dicyclic.Tails

set_option maxHeartbeats 600000

def q (n : Nat) : Rat := (1/2 : Rat)^n

@[simp] theorem q_zero : q 0 = 1 := by simp [q]
theorem q_step (n : Nat) : q (n+1) = q n * (1/2) := Rat.pow_succ _ _
theorem q_pos (n : Nat) : 0 < q n := Rat.pow_pos (by decide +kernel)
theorem q_nn (n : Nat) : 0 ≤ q n := Rat.le_of_lt (q_pos n)

theorem q_mono {n m : Nat} (h : n ≤ m) : q m ≤ q n := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [q_step]
    have := q_nn m
    grind

theorem q_one (n : Nat) : q n ≤ 1 := by
  simpa only [q_zero] using q_mono (Nat.zero_le n)

def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))

theorem P_unit (n : Nat) : 0 ≤ P n ∧ P n ≤ 1 := by
  induction n with
  | zero => rw [P]; decide +kernel
  | succ n ih =>
    rw [P]
    have hn : 0 ≤ 1 - q (n+1) := by have := q_one (n+1); grind
    have hu : 1 - q (n+1) ≤ 1 := by have := q_nn (n+1); grind
    exact ⟨Rat.mul_nonneg ih.1 hn, Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left hu ih.1) (by rw [Rat.mul_one]; exact ih.2)⟩

theorem P_relative {a b : Nat} (h : a ≤ b) :
    P a * (1 - q a + q b) ≤ P b ∧ P b ≤ P a := by
  induction h with
  | refl => constructor <;> grind
  | @step b _ ih =>
    rw [P]
    have h1 := Rat.mul_le_mul_of_nonneg_right ih.2 (q_nn (b+1))
    have h2 := Rat.mul_nonneg (P_unit b).1 (q_nn (b+1))
    rw [q_step] at h1 h2 ⊢
    grind

theorem P_floor (b : Nat) : 1/4 ≤ P b := by
  cases b with
  | zero => rw [P]; decide +kernel
  | succ n =>
    have h := (P_relative (show 1 ≤ n+1 by omega)).1
    rw [show P 1 = 1/2 by decide +kernel, show q 1 = 1/2 by decide +kernel] at h
    have := q_nn (n+1)
    grind

theorem P_pos (a : Nat) : 0 < P a := by have := P_floor a; grind

def recip (a : Nat) := (P a)⁻¹

theorem recip_pos (a : Nat) : 0 < recip a := Rat.inv_pos.mpr (P_pos a)
theorem recip_nn (a : Nat) : 0 ≤ recip a := Rat.le_of_lt (recip_pos a)
theorem recip_bound (a : Nat) : recip a ≤ 4 := by
  apply Rat.le_of_mul_le_mul_right _ (P_pos a)
  rw [recip, Rat.inv_mul_cancel _ (Rat.ne_of_gt (P_pos a))]
  have := P_floor a
  grind

/-- Relative reweighting, including all increments of the even multiplicity. -/
theorem recip_pair {a b : Nat} (h : a ≤ b) :
    recip a ≤ recip b ∧ (1 - q a) * recip b ≤ recip a := by
  have ha := P_pos a
  have hb := P_pos b
  have ea : P a * recip a = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt ha)
  have eb : P b * recip b = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)
  obtain ⟨hl,hu⟩ := P_relative h
  have hlo : P a * (1-q a) ≤ P b := by
    have := Rat.mul_nonneg (P_unit a).1 (q_nn b)
    grind
  constructor
  · apply Rat.le_of_mul_le_mul_left _ ha
    rw [ea, ← eb]
    exact Rat.mul_le_mul_of_nonneg_right hu (recip_nn b)
  · apply Rat.le_of_mul_le_mul_left _ ha
    rw [ea, ← Rat.mul_assoc]
    apply Rat.le_trans (b := P b * recip b) _ (by rw [eb]; exact Rat.le_refl)
    exact Rat.mul_le_mul_of_nonneg_right hlo (recip_nn b)

def signed : Nat → List Int
  | 0 => [0]
  | n+1 => (n+1 : Int) :: -(n+1 : Int) :: signed n

def unsigned : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: unsigned n

def sum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a::xs, f => f a + sum xs f

def gauss (a i : Int) : Rat := q (i * (i + a)).toNat
def square (i : Nat) : Rat := q (i*i)
def Z (a : Int) (n : Nat) := sum (signed n) (gauss a)
def Y (n : Nat) := sum (unsigned n) square
def U (n : Nat) := 4 * q (n*(n+1))
def V (n : Nat) := 2 * q ((n+1)*(n+1))

private theorem gauss_each {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) :
    gauss a (n+1) ≤ q (n*(n+1)) ∧ gauss a (-(n+1)) ≤ q (n*(n+1)) := by
  have hv : (0 : Int) ≤ n+1 := by omega
  have h := Int.mul_le_mul_of_nonneg_left ha hv
  have h' := Int.mul_le_mul_of_nonneg_left ha' hv
  have hl : ((n*(n+1) : Nat) : Int) ≤ (n+1 : Int)*(n+1+a) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  have hr : ((n*(n+1) : Nat) : Int) ≤ -(n+1 : Int)*(-(n+1)+a) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  unfold gauss
  constructor <;> apply q_mono <;> omega

private theorem half {a b : Nat} (h : a+1 ≤ b) : q b ≤ q a * (1/2) := by
  rw [← q_step]
  exact q_mono h

theorem gauss_tail {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) :
    Z a n + U n ≤ Z a L + U L := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hq := half (show n*(n+1)+1 ≤ (n+1)*(n+1+1) by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    have h1 := gauss_each ha ha' n
    have hz : Z a (n+1) = gauss a (n+1) + (gauss a (-(n+1)) + Z a n) := by
      simp only [Z, signed, sum]
    rw [hz]
    unfold U at *
    grind

theorem square_tail {L n : Nat} (h : L ≤ n) : Y n + V n ≤ Y L + V L := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hq := half (show (n+1)*(n+1)+1 ≤ (n+1+1)*(n+1+1) by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    have hy : Y (n+1) = q ((n+1)*(n+1)) + Y n := by simp only [Y, unsigned, sum, square]
    rw [hy]
    unfold V at *
    grind

theorem gauss_total {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) : Z a n ≤ 3 := by
  by_cases hn : 2 ≤ n
  · have h := gauss_tail ha ha' hn
    have hu : 0 ≤ U n := Rat.mul_nonneg (by decide +kernel) (q_nn _)
    have h0 : Z a 2 + U 2 ≤ 3 := by
      have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl | rfl <;> decide +kernel
    grind
  · have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have : n = 0 ∨ n = 1 := by omega
    rcases ‹a = -1 ∨ a = 0 ∨ a = 1› with rfl | rfl | rfl <;>
      rcases ‹n = 0 ∨ n = 1› with rfl | rfl <;> decide +kernel

theorem square_total (n : Nat) : Y n ≤ 2 := by
  have h := square_tail (Nat.zero_le n)
  have hv : 0 ≤ V n := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have h0 : Y 0 + V 0 ≤ 2 := by decide +kernel
  grind

/-- Expose the first column. Combine the two exceptional columns into
one term of weight 2 q(R+1) and the other columns into weight 1-q(R). -/
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c

def factor (k r c : Nat) := q k + (1 - q k) * probability r c

theorem probability_unit (r c : Nat) : 0 ≤ probability r c ∧ probability r c ≤ 1 := by
  induction c generalizing r with
  | zero => cases r <;> rw [probability] <;> decide +kernel
  | succ c ih =>
    cases r with
    | zero => rw [probability]; decide +kernel
    | succ r =>
      have h := ih r
      have h' := ih (r+1)
      have hn : 0 ≤ 1 - q r := by have := q_one r; grind
      have h1 := Rat.mul_nonneg hn h.1
      have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hn
      have h3 := Rat.mul_nonneg (q_nn r) h'.1
      have h4 := Rat.mul_le_mul_of_nonneg_left h'.2 (q_nn r)
      have h5 := q_nn r
      rw [probability, q_step]
      grind

theorem factor_unit (k r c : Nat) : 0 ≤ factor k r c ∧ factor k r c ≤ 1 := by
  have h := probability_unit r c
  have hn : 0 ≤ 1 - q k := by have := q_one k; grind
  have h1 := Rat.mul_nonneg hn h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hn
  have h3 := q_nn k
  unfold factor
  grind

/-- A single common increment of both matrix dimensions. -/
theorem first_column (r c : Nat) :
    probability (r+1) (c+1) ≤ probability r c + q r ∧
    probability r c ≤ probability (r+1) (c+1) + q r := by
  have h := probability_unit r c
  have h' := probability_unit (r+1) c
  have h1 := Rat.mul_nonneg (q_nn r) h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 (q_nn r)
  have h3 := Rat.mul_nonneg (q_nn r) h'.1
  have h4 := Rat.mul_le_mul_of_nonneg_left h'.2 (q_nn r)
  have h5 := q_nn r
  rw [probability, q_step]
  grind

theorem diagonal (r c t : Nat) :
    probability (r+t) (c+t) + 2*q (r+t) ≤ probability r c + 2*q r ∧
    probability r c + 2*q (r+t) ≤ probability (r+t) (c+t) + 2*q r := by
  induction t with
  | zero => simp only [Nat.add_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ t ih =>
    have := first_column (r+t) (c+t)
    rw [← Nat.add_assoc, ← Nat.add_assoc, q_step]
    grind

def eps := q 50
def slack := 1 - q 20

theorem factor_shift (k r c t : Nat) (hr : 52 ≤ r) :
    factor k (r+t) (c+t) ≤ factor k r c + eps ∧
    factor k r c ≤ factor k (r+t) (c+t) + eps := by
  have h := diagonal r c t
  have hq := q_nn (r+t)
  have hn : 0 ≤ 1 - q k := by have := q_one k; grind
  have hl := Rat.mul_le_mul_of_nonneg_left h.1 hn
  have hu := Rat.mul_le_mul_of_nonneg_left h.2 hn
  have hg := Rat.mul_nonneg hn hq
  have hk := Rat.mul_nonneg (q_nn k) (q_nn r)
  have h1 := q_mono hr
  have h2 : 2*q 52 ≤ eps := by decide +kernel
  unfold factor
  grind

theorem slack_pair {a b : Nat} (ha : 20 ≤ a) (h : a ≤ b) :
    recip a ≤ recip b ∧ slack * recip b ≤ recip a := by
  have h1 := recip_pair h
  have h2 := Rat.mul_le_mul_of_nonneg_right (q_mono ha) (recip_nn b)
  unfold slack
  grind


variable {α : Type}

theorem sum_nonneg (xs : List α) {f : α → Rat} (h : ∀ i ∈ xs, 0 ≤ f i) :
    0 ≤ sum xs f := by
  induction xs with
  | nil => rw [sum]; exact Rat.le_refl
  | cons a xs ih =>
    rw [sum]
    exact Rat.add_nonneg (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem sum_mono (xs : List α) {f g : α → Rat} (h : ∀ i ∈ xs, f i ≤ g i) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => simp only [sum]; exact Rat.le_refl
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih fun i hi => h i (by simp [hi])
    simp only [sum]
    grind

theorem sum_left (xs : List α) (a : Rat) (f : α → Rat) :
    sum xs (fun x => a * f x) = a * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum, sum, ih, Rat.mul_add]

theorem sum_right (xs : List α) (a : Rat) (f : α → Rat) :
    sum xs (fun x => f x * a) = sum xs f * a := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum, sum, ih, Rat.add_mul]

theorem sum_sub (xs : List α) (f g : α → Rat) :
    sum xs (fun x => f x - g x) = sum xs f - sum xs g := by
  induction xs with
  | nil => simp only [sum]; decide +kernel
  | cons x xs ih => rw [sum, sum, sum, ih]; grind

theorem signed_mono {L n : Nat} (h : L ≤ n) {f : Int → Rat} (hp : ∀ i, 0 ≤ f i) :
    sum (signed L) f ≤ sum (signed n) f := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp1 := hp (n+1)
    have hp2 := hp (-(n+1))
    simp only [signed, sum]
    grind

theorem unsigned_mono {L n : Nat} (h : L ≤ n) {f : Nat → Rat} (hp : ∀ i, 0 ≤ f i) :
    sum (unsigned L) f ≤ sum (unsigned n) f := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp1 := hp (n+1)
    simp only [unsigned, sum]
    grind

abbrev Kernel := Int → Int → Int → Int → Nat → Rat

def box (n : Nat) (f : Kernel) :=
  sum (signed n) fun i => sum (signed n) fun j =>
  sum (signed n) fun u => sum (signed n) fun v =>
  sum (unsigned n) fun b => f i j u v b

theorem box_sub (n : Nat) (f g : Kernel) :
    box n (fun i j u v b => f i j u v b - g i j u v b) = box n f - box n g := by
  simp only [box, sum_sub]

theorem box_left (n : Nat) (a : Rat) (f : Kernel) :
    box n (fun i j u v b => a * f i j u v b) = a * box n f := by
  simp only [box, sum_left]

theorem box_cmp (n : Nat) {f g : Kernel}
    (h : ∀ i ∈ signed n, ∀ j ∈ signed n, ∀ u ∈ signed n, ∀ v ∈ signed n,
      ∀ b ∈ unsigned n, f i j u v b ≤ g i j u v b) : box n f ≤ box n g := by
  unfold box
  exact sum_mono _ fun i hi => sum_mono _ fun j hj => sum_mono _ fun u hu =>
    sum_mono _ fun v hv => sum_mono _ fun b hb => h i hi j hj u hu v hv b hb

theorem box_mono {f : Kernel} {L n : Nat} (h : L ≤ n)
    (hp : ∀ i j u v b, 0 ≤ f i j u v b) : box L f ≤ box n f := by
  unfold box
  apply Rat.le_trans (signed_mono h fun i => sum_nonneg _ fun j _ =>
    sum_nonneg _ fun u _ => sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro i _
  apply Rat.le_trans (signed_mono h fun j => sum_nonneg _ fun u _ =>
    sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro j _
  apply Rat.le_trans (signed_mono h fun u => sum_nonneg _ fun v _ =>
    sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro u _
  apply Rat.le_trans (signed_mono h fun v => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro v _
  exact unsigned_mono h (hp i j u v)

/-- Exact product majorant: two flag-gap and two intersection denominators. -/
def major (a c : Int) : Kernel := fun i j u v b =>
  256 * (gauss a i * (gauss c j * (gauss a u * (gauss c v * square b))))

theorem major_exact (a c : Int) (n : Nat) :
    box n (major a c) = 256 * (Z a n * (Z c n * (Z a n * (Z c n * Y n)))) := by
  simp only [box, major, Z, Y, sum_left, sum_right]


theorem prod_le {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a*c ≤ b*d := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
      (Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab))

private structure Range (l n M E : Rat) : Prop where
  nn : 0 ≤ l
  pos : 0 ≤ n
  hi : n ≤ M
  lo : l ≤ M
  err : n - l ≤ E
  em : 0 ≤ E

private theorem Range.mul {l n M E l' n' M' E' : Rat}
    (h : Range l n M E) (g : Range l' n' M' E') :
    Range (l*l') (n*n') (M*M') (E*M' + M*E') := by
  have hm := Rat.le_trans h.pos h.hi
  have gm := Rat.le_trans g.pos g.hi
  refine ⟨Rat.mul_nonneg h.nn g.nn, Rat.mul_nonneg h.pos g.pos,
    prod_le h.pos g.pos h.hi g.hi, prod_le h.nn g.nn h.lo g.lo, ?_,
    Rat.add_nonneg (Rat.mul_nonneg h.em gm) (Rat.mul_nonneg hm g.em)⟩
  have hl := Rat.mul_le_mul_of_nonneg_right h.err g.pos
  have hr := Rat.mul_le_mul_of_nonneg_left g.err h.nn
  have h1 := Rat.mul_le_mul_of_nonneg_left g.hi h.em
  have h2 := Rat.mul_le_mul_of_nonneg_right h.lo g.em
  grind

private theorem zRange {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) :
    Range (Z a L) (Z a n) 3 (U L) := by
  have hu (b : Nat) : 0 ≤ U b := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have hz (b : Nat) : 0 ≤ Z a b := sum_nonneg _ (fun i _ => q_nn _)
  refine ⟨hz _, hz _, gauss_total ha ha' n, gauss_total ha ha' L, ?_, hu _⟩
  have ht := gauss_tail ha ha' h
  have := hu n
  grind

private theorem yRange {L n : Nat} (h : L ≤ n) : Range (Y L) (Y n) 2 (V L) := by
  have hv (b : Nat) : 0 ≤ V b := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have hy (b : Nat) : 0 ≤ Y b := sum_nonneg _ (fun i _ => q_nn _)
  refine ⟨hy _, hy _, square_total n, square_total L, ?_, hv _⟩
  have ht := square_tail h
  have := hv n
  grind

def tail (L : Nat) := 512 * (432*q (L*(L+1)) + 81*q ((L+1)*(L+1)))

theorem major_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) :
    box n (major a c) - box L (major a c) ≤ tail L := by
  have x := zRange ha ha' h
  have y := zRange hc hc' h
  have e := (x.mul (y.mul (x.mul (y.mul (yRange h))))).err
  rw [major_exact, major_exact]
  unfold U V at e
  unfold tail
  grind

theorem dominated_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) {f : Kernel}
    (hf : ∀ i j u v b, f i j u v b ≤ major a c i j u v b) :
    box n f ≤ box L f + tail L := by
  have hh := box_mono (f := fun i j u v b => major a c i j u v b - f i j u v b)
    h (fun i j u v b => (Rat.le_iff_sub_nonneg _ _).mp (hf i j u v b))
  rw [box_sub, box_sub] at hh
  have he := major_tail ha ha' hc hc' h
  grind


/-- Parameters d=0 give §6.1 and e=0 gives §6.2. The short
multiplicity is 2*d+e and the parity is s. -/
structure Params where
  s : Nat
  e : Nat
  d : Nat
  hs : s ≤ 1
  he : e ≤ 1

namespace Params

variable (p : Params)

def A : Int := 1 - (p.s : Int)
def C : Int := 1 - (p.s : Int) - (p.e : Int)
def gap (i j : Int) := ((p.d : Int) + j - i).toNat
def ok (i j : Int) := i ≤ (p.d : Int) + j
instance (i j : Int) : Decidable (p.ok i j) := by unfold ok; infer_instance

def h (j v : Int) (b : Nat) := b + (j + v - p.s - p.e).toNat
def k (j v : Int) (b : Nat) := b + ((p.s : Int) + p.e - j - v).toNat
def rows (i j u v : Int) (b : Nat) := p.k j v b + p.gap i j + p.gap u v
def cols (j v : Int) (b : Nat) := p.h j v b + 2*p.d + p.e
def F (i j u v : Int) (b : Nat) :=
  factor (p.k j v b) (p.rows i j u v b) (p.cols j v b)

def bare (i j u v : Int) (b : Nat) :=
  gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v *
    (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))

def mass (i j u v : Int) (b : Nat) :=
  if p.ok i j ∧ p.ok u v then
    p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v))
  else 0

def kernel (top : Bool) : Kernel := fun i j u v b =>
  if top then p.mass i j u v b * p.F i j u v b else p.mass i j u v b

def partialSum (top : Bool) (n : Nat) := box n (p.kernel top)

theorem bare_nn (i j u v : Int) (b : Nat) : 0 ≤ p.bare i j u v b := by
  unfold bare gauss
  repeat' first | apply Rat.mul_nonneg | apply q_nn | apply recip_nn

theorem mass_nn (i j u v : Int) (b : Nat) : 0 ≤ p.mass i j u v b := by
  unfold mass
  split
  · exact Rat.mul_nonneg (p.bare_nn i j u v b) (Rat.mul_nonneg (recip_nn _) (recip_nn _))
  · exact Rat.le_refl

theorem kernel_unit (top : Bool) (i j u v : Int) (b : Nat) :
    0 ≤ p.kernel top i j u v b ∧ p.kernel top i j u v b ≤ p.mass i j u v b := by
  have hn := p.mass_nn i j u v b
  have hf : 0 ≤ p.F i j u v b ∧ p.F i j u v b ≤ 1 := factor_unit _ _ _
  cases top with
  | false => exact ⟨hn, Rat.le_refl⟩
  | true =>
    have hh := Rat.mul_le_mul_of_nonneg_left hf.2 hn
    rw [Rat.mul_one] at hh
    exact ⟨Rat.mul_nonneg hn hf.1, hh⟩

theorem mass_dom (i j u v : Int) (b : Nat) :
    p.mass i j u v b ≤ major p.A p.C i j u v b := by
  have hg (a x : Int) : 0 ≤ gauss a x := q_nn _
  have g : 0 ≤ gauss p.A i * (gauss p.C j * (gauss p.A u * gauss p.C v)) :=
    Rat.mul_nonneg (hg _ _) (Rat.mul_nonneg (hg _ _) (Rat.mul_nonneg (hg _ _) (hg _ _)))
  have hb : 0 ≤ square b := q_nn _
  have hk : q (p.h j v b * p.k j v b) ≤ square b :=
    q_mono (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hr (m n : Nat) : recip m * recip n ≤ 16 := by
    have hh := prod_le (recip_nn _) (recip_nn _) (recip_bound m) (recip_bound n)
    exact Rat.le_trans hh (by decide +kernel)
  have hm := Rat.mul_le_mul_of_nonneg_left hk g
  unfold mass
  split
  · have h1 := Rat.mul_le_mul_of_nonneg_left (hr (p.gap i j) (p.gap u v)) (p.bare_nn i j u v b)
    have h2 := Rat.mul_le_mul_of_nonneg_left (hr (p.h j v b) (p.k j v b))
      (Rat.mul_nonneg g (q_nn (p.h j v b * p.k j v b)))
    unfold bare at h1 ⊢
    unfold major
    grind
  · unfold major
    have := Rat.mul_nonneg g hb
    grind

theorem partial_mono {L n : Nat} (h : L ≤ n) (top : Bool) :
    p.partialSum top L ≤ p.partialSum top n :=
  box_mono h fun i j u v b => (p.kernel_unit top i j u v b).1

theorem partial_tail {L n : Nat} (h : L ≤ n) (top : Bool) :
    p.partialSum top n ≤ p.partialSum top L + tail L := by
  have hs := p.hs
  have he := p.he
  apply dominated_tail (a := p.A) (c := p.C) (by unfold A; omega) (by unfold A; omega)
    (by unfold C; omega) (by unfold C; omega) h
  exact fun i j u v b => Rat.le_trans (p.kernel_unit top i j u v b).2 (p.mass_dom i j u v b)

end Params


theorem tail_pos (L : Nat) : 0 < tail L := by
  have h := q_pos (L*(L+1))
  have k := q_pos ((L+1)*(L+1))
  unfold tail
  grind

theorem tail_decay (n : Nat) : tail n * ((n : Rat)+1) ≤ 262656 := by
  have h1 : q n * ((n : Rat)+1) ≤ 1 := by
    induction n with
    | zero => rw [q_zero]; decide +kernel
    | succ n ih =>
      have := q_one n
      rw [q_step, Rat.natCast_add, Rat.natCast_ofNat]
      grind
  have h2 : n ≤ n*(n+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h3 : n ≤ (n+1)*(n+1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hd : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  have hl := Rat.mul_le_mul_of_nonneg_right (q_mono h2) hd
  have hr := Rat.mul_le_mul_of_nonneg_right (q_mono h3) hd
  unfold tail
  grind

theorem tail_small (x : Rat) (hx : 0 < x) :
    ∃ L : Nat, ∀ n, L ≤ n → tail n < x := by
  let L := (262656 / x).floor.toNat
  refine ⟨L, fun n hn => ?_⟩
  have hn' : ((262656 / x).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold L at hn
    omega
  have hf := Rat.lt_floor_add_one (262656 / x)
  have h : 262656 / x < (n : Rat) + 1 := by grind
  have hu := (Rat.div_lt_iff hx).mp h
  have hd := tail_decay n
  have hpos : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  apply Rat.lt_of_mul_lt_mul_right _ hpos
  grind

namespace Params

variable (p : Params)

theorem denom_pos (n : Nat) : 0 < p.partialSum false n := by
  have h : 0 < p.partialSum false 0 := by
    have h0 : p.ok 0 0 := by unfold ok; omega
    simp only [partialSum, box, signed, unsigned, sum, kernel, Bool.false_eq_true,
      ↓reduceIte, mass, h0, and_self, Rat.add_zero]
    unfold bare gauss
    repeat' first | apply Rat.mul_pos | apply q_pos | apply recip_pos
  have := p.partial_mono (Nat.zero_le n) false
  grind

theorem unit (n : Nat) : 0 ≤ p.partialSum true n ∧ p.partialSum true n ≤ p.partialSum false n := by
  constructor
  · unfold partialSum box
    exact sum_nonneg _ fun i _ => sum_nonneg _ fun j _ => sum_nonneg _ fun u _ =>
      sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => (p.kernel_unit true i j u v b).1
  · exact box_cmp n fun i _ j _ u _ v _ b _ => (p.kernel_unit true i j u v b).2

theorem all_boxes (top : Bool) (L n : Nat) :
    p.partialSum top n ≤ p.partialSum top L + tail L := by
  cases Nat.le_total L n with
  | inl h => exact p.partial_tail h top
  | inr h =>
    have := p.partial_mono h top
    have := tail_pos L
    grind

/-- Lower Dedekind cut of the ratio of the two suprema: the numerator
has a partial sum above x times a positive upper bound for the denominator.
This definition does not refer to the truncation error estimate. -/
def meanCut (x : Rat) : Prop :=
  ∃ n : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, p.partialSum false j ≤ b) ∧
    x * b < p.partialSum true n

def lower (L : Nat) := p.partialSum true L / (p.partialSum false L + tail L)
def upper (L : Nat) := (p.partialSum true L + tail L) / p.partialSum false L

theorem lower_mem {x : Rat} {L : Nat} (hx : x < p.lower L) : p.meanCut x := by
  have hd := p.denom_pos L
  have ht := tail_pos L
  have hb : 0 < p.partialSum false L + tail L := by grind
  exact ⟨L, _, hb, p.all_boxes false L, (Rat.lt_div_iff hb).mp hx⟩

theorem upper_bound {x : Rat} (hx : p.meanCut x) (L : Nat) : x < p.upper L := by
  obtain ⟨n,b,hb,hu,hx⟩ := hx
  have hd := p.denom_pos L
  have ha := p.all_boxes true L n
  have ht := tail_pos L
  apply (Rat.lt_div_iff hd).mpr
  cases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with
  | inl h =>
    have := Rat.mul_le_mul_of_nonneg_left (hu L) h
    grind
  | inr h =>
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    have := (p.unit L).1
    grind

/-- Exhaustion by finite enclosures is exact as a statement about cuts. -/
theorem mean_iff (x : Rat) :
    p.meanCut x ↔ ∃ L, x < p.lower L := by
  refine ⟨?_, fun ⟨_,hx⟩ => p.lower_mem hx⟩
  rintro ⟨n,b,hb,hu,hx⟩
  have ht : 0 < p.partialSum true n - x*b := by grind
  cases (Rat.le_total : x ≤ 0 ∨ 0 ≤ x) with
  | inl h =>
    refine ⟨n, (Rat.lt_div_iff (by have := p.denom_pos n; have := tail_pos n; grind)).mpr ?_⟩
    have h0 := (p.unit n).1
    have hd := p.denom_pos n
    have ht := tail_pos n
    by_cases hz : x = 0
    · subst x; grind
    · have hz' : x < 0 := Rat.lt_of_le_of_ne h hz
      have := Rat.mul_lt_mul_of_pos_right hz'
        (show 0 < p.partialSum false n + tail n by grind)
      grind
  | inr h =>
    have hpos : 0 < x+1 := by grind
    have he : 0 < (p.partialSum true n - x*b) / (x+1) :=
      (Rat.lt_div_iff hpos).mpr (by grind)
    obtain ⟨m, hm⟩ := tail_small _ he
    let L := n+m
    have ht' := (Rat.lt_div_iff hpos).mp (hm L (by unfold L; omega))
    have hg := p.partial_mono (show n ≤ L by unfold L; omega) true
    have h1 := Rat.mul_le_mul_of_nonneg_left (hu L) h
    have h2 := tail_pos L
    have h3 := p.denom_pos L
    refine ⟨L, (Rat.lt_div_iff (by grind)).mpr ?_⟩
    grind

end Params


def rho := (slack*slack)⁻¹
def loss := rho - 1 + eps

theorem slack_pos : 0 < slack := by decide +kernel
theorem rho_ge : 1 ≤ rho := by decide +kernel
theorem loss_pos : 0 ≤ loss := by decide +kernel
theorem loss_small : 1/100000 + 2*loss < 17/1000000 := by decide +kernel

private theorem two_weights {a b u v : Nat} (ha : 20 ≤ a) (hu : 20 ≤ u)
    (hab : a ≤ b) (huv : u ≤ v) :
    recip a * recip u ≤ recip b * recip v ∧
    recip b * recip v ≤ rho * (recip a * recip u) := by
  have x := slack_pair ha hab
  have y := slack_pair hu huv
  refine ⟨prod_le (recip_nn _) (recip_nn _) x.1 y.1, ?_⟩
  have sp := Rat.le_of_lt slack_pos
  have z := prod_le (Rat.mul_nonneg sp (recip_nn _)) (Rat.mul_nonneg sp (recip_nn _))
    x.2 y.2
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos slack_pos slack_pos)
  rw [← Rat.mul_assoc _ rho, show slack*slack*rho = 1 by decide +kernel, Rat.one_mul]
  grind

structure Shift (a b a' b' : Rat) : Prop where
  bd : b ≤ b'
  bu : b' ≤ rho * b
  ad : a - eps * b ≤ a'
  au : a' - eps * b' ≤ rho * a

private theorem local_shift {b b' f f' : Rat} (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ f')
    (h : b ≤ b') (hu : b' ≤ rho * b) (ht : f' ≤ f + eps) (hl : f ≤ f' + eps) :
    Shift (b*f) b (b'*f') b' := by
  refine ⟨h,hu,?_,?_⟩
  · have h1 := Rat.mul_le_mul_of_nonneg_left hl hb
    have h2 := Rat.mul_le_mul_of_nonneg_right h hg
    grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_trans hb h)
    have h2 := Rat.mul_le_mul_of_nonneg_right hu hf
    grind

private theorem shift_sum (xs : List α) {a b a' b' : α → Rat}
    (h : ∀ i ∈ xs, Shift (a i) (b i) (a' i) (b' i)) :
    Shift (sum xs a) (sum xs b) (sum xs a') (sum xs b') := by
  constructor
  · exact sum_mono xs fun i hi => (h i hi).bd
  · rw [← sum_left]
    exact sum_mono xs fun i hi => (h i hi).bu
  · rw [← sum_left, ← sum_sub]
    exact sum_mono xs fun i hi => (h i hi).ad
  · rw [← sum_left, ← sum_left, ← sum_sub]
    exact sum_mono xs fun i hi => (h i hi).au

private theorem signed6 (i : Int) (hi : i ∈ signed 6) : -6 ≤ i ∧ i ≤ 6 := by
  simp only [signed, List.mem_cons, List.not_mem_nil, or_false] at hi
  omega

def centered (s d : Nat) (hs : s ≤ 1) : Params := ⟨s,0,d,hs,Nat.zero_le _⟩

private theorem cell_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d)
    (i j u v : Int) (hi : i ∈ signed 6) (hj : j ∈ signed 6)
    (hu : u ∈ signed 6) (hv : v ∈ signed 6) (b : Nat) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.kernel true i j u v b) (p.kernel false i j u v b)
      (r.kernel true i j u v b) (r.kernel false i j u v b) := by
  let p := centered s 32 hs
  let r := centered s d hs
  have i' := signed6 i hi
  have j' := signed6 j hj
  have u' := signed6 u hu
  have v' := signed6 v hv
  have hp : p.ok i j ∧ p.ok u v := by unfold Params.ok p centered; dsimp; omega
  have hr : r.ok i j ∧ r.ok u v := by unfold Params.ok r centered; dsimp; omega
  have hq : 20 ≤ p.gap i j ∧ 20 ≤ p.gap u v ∧ p.gap i j ≤ r.gap i j ∧
      p.gap u v ≤ r.gap u v := by
    unfold Params.gap p r centered
    dsimp
    omega
  have hw := two_weights hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hx := p.bare_nn i j u v b
  have h1 := Rat.mul_le_mul_of_nonneg_left hw.1 hx
  have h2 := Rat.mul_le_mul_of_nonneg_left hw.2 hx
  have hm : p.mass i j u v b ≤ r.mass i j u v b ∧
      r.mass i j u v b ≤ rho * p.mass i j u v b := by
    simp only [Params.mass, ite_eq_left hp, ite_eq_left hr]
    rw [show r.bare i j u v b = p.bare i j u v b from rfl]
    exact ⟨h1, Rat.le_trans h2 (by rw [← Rat.mul_assoc, Rat.mul_comm _ rho, Rat.mul_assoc]; exact Rat.le_refl)⟩
  let t := 2*(d-32)
  have hrr : 52 ≤ p.rows i j u v b ∧ r.rows i j u v b = p.rows i j u v b + t ∧
      r.cols j v b = p.cols j v b + t := by
    unfold Params.rows Params.cols Params.gap Params.k Params.h p r centered t
    dsimp
    omega
  have hF : r.F i j u v b ≤ p.F i j u v b + eps ∧
      p.F i j u v b ≤ r.F i j u v b + eps := by
    unfold Params.F
    rw [hrr.2.1,hrr.2.2]
    exact factor_shift _ _ _ _ hrr.1
  exact local_shift (p.mass_nn i j u v b) (factor_unit _ _ _).1 (factor_unit _ _ _).1
    hm.1 hm.2 hF.1 hF.2

theorem finite_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.partialSum true 6) (p.partialSum false 6)
      (r.partialSum true 6) (r.partialSum false 6) := by
  dsimp only
  unfold Params.partialSum box
  exact shift_sum _ fun i hi => shift_sum _ fun j hj => shift_sum _ fun u hu =>
    shift_sum _ fun v hv => shift_sum _ fun b _ => cell_shift hs hd i j u v hi hj hu hv b


private theorem compare_lower {a b a' b' t : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ b) (ht : 0 < t) (h : Shift a b a' b') :
    a / (b+t) ≤ a' / (b'+t) + loss := by
  have hb' := h.bd
  have hd : 0 < b+t := by grind
  have hd' : 0 < b'+t := by grind
  have hz : 0 ≤ a / (b+t) := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.zero_mul]
    exact ha
  have hu : a / (b+t) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.one_mul]
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h.bu hz
  have h2 := Rat.mul_le_mul_of_nonneg_left hu
    (Rat.mul_nonneg (show 0 ≤ rho-1 by have := rho_ge; grind) (Rat.le_of_lt hb))
  have h3 := Rat.mul_le_mul_of_nonneg_left (show b ≤ b'+t by grind) loss_pos
  have h4 := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt hd)
  have h5 := h.ad
  apply Rat.le_of_mul_le_mul_right _ hd'
  rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd')]
  unfold loss at h3 ⊢
  grind

private theorem compare_upper {a b a' b' t : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ b) (ht : 0 < t) (h : Shift a b a' b') :
    (a'+t) / b' ≤ (a+t) / b + loss := by
  have h0 := h.bd
  have hb' : 0 < b' := by grind
  have hz : 0 ≤ (a+t) / b := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.zero_mul]
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h0 hz
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hle h0)
    (show 0 ≤ rho-1 by have := rho_ge; grind)
  have h3 := h.au
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at h1
  apply Rat.le_of_mul_le_mul_right _ hb'
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb')]
  unfold loss
  grind

theorem enclosure_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    p.lower 6 ≤ r.lower 6 + loss ∧ r.upper 6 ≤ p.upper 6 + loss := by
  have h := finite_shift hs hd
  have hu := (centered s 32 hs).unit 6
  have hp := (centered s 32 hs).denom_pos 6
  exact ⟨compare_lower hu.1 hp hu.2 (tail_pos 6) h, compare_upper hu.1 hp hu.2 (tail_pos 6) h⟩

def even (d : Nat) := centered 0 d (by decide)
def odd (d : Nat) := centered 1 d (by decide)

/-- Transfer from a comparison in the ungrouped 6-box at min(d,32).
The cut on the odd side has a rational upper endpoint whose translate
by 10^{-5} belongs to the even cut. -/
theorem transfer (d : Nat)
    (finite : (odd (min d 32)).upper 6 + 17/1000000 < (even (min d 32)).lower 6) :
    ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) := by
  refine ⟨(odd d).upper 6, fun y hy => (odd d).upper_bound hy 6, (even d).lower_mem (L := 6) ?_⟩
  cases Nat.le_total d 32 with
  | inl h => rw [Nat.min_eq_left h] at finite; grind
  | inr h =>
    rw [Nat.min_eq_right h] at finite
    have he : (even 32).lower 6 ≤ (even d).lower 6 + loss :=
      (enclosure_shift (s := 0) (by decide) h).1
    have ho : (odd d).upper 6 ≤ (odd 32).upper 6 + loss :=
      (enclosure_shift (s := 1) (by decide) h).2
    have := loss_small
    grind


open Dicyclic.Bounds

theorem q_add (a b : Nat) : q (a+b) = q a * q b := by
  induction b with
  | zero => rw [Nat.add_zero, q_zero, Rat.mul_one]
  | succ b ih => rw [← Nat.add_assoc, q_step, ih, q_step b, Rat.mul_assoc]

theorem q_clear (n : Nat) : ((2^n : Nat) : Rat) * q n = 1 := by
  induction n with
  | zero => rw [q_zero]; decide +kernel
  | succ n ih =>
    rw [Nat.pow_succ, Rat.natCast_mul, Rat.natCast_ofNat, q_step]
    grind

theorem cast_minus {n a : Nat} (h : a ≤ n) : ((n-a : Nat) : Rat) = (n : Rat) - a := by
  have hi := congrArg (fun z : Nat => (z : Rat)) (Nat.sub_add_cancel h)
  simp only [Rat.natCast_add] at hi
  grind

private theorem tri_next (n : Nat) : tri (n+1) = tri n + (n+1) := by
  unfold tri
  rw [show (n+1)*(n+1+1) = n*(n+1)+(n+1)*2 by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega,
    Nat.add_mul_div_right _ _ (by decide)]

theorem P_clear (a : Nat) : (Bounds.odd a : Rat) * q (tri a) = P a := by
  induction a with
  | zero => rw [P]; decide +kernel
  | succ a ih =>
    rw [Bounds.odd, Rat.natCast_mul, cast_minus (show 1 ≤ 2^(a+1) from Nat.two_pow_pos _), Rat.natCast_ofNat,
      tri_next, q_add, P, ← ih]
    have := q_clear (a+1)
    grind

theorem odd_clear (a : Nat) : (Bounds.odd a : Rat) * (q (tri a) * recip a) = 1 := by
  rw [← Rat.mul_assoc, P_clear, recip]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos a))

theorem hit_clear (r c : Nat) :
    (Bounds.hit r c : Rat) * q (r*c) = probability r c := by
  induction c generalizing r with
  | zero => cases r <;> rw [Bounds.hit, probability] <;> simp
  | succ c ih =>
    cases r with
    | zero => rw [Bounds.hit, probability]; simp
    | succ r =>
      have h2 : 2 ≤ 2^(r+1) := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ r+1 by omega)
      rw [Bounds.hit, Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul,
        cast_minus h2, Rat.natCast_ofNat, probability, ← ih, ← ih,
        Nat.mul_succ, q_add]
      have h := q_clear ((r+1)*c)
      have h' := q_clear (r+1)
      have hc := q_clear c
      rw [Nat.succ_mul, q_add] at h ⊢
      rw [q_step] at h' ⊢
      grind


open Dicyclic.Bounds Dicyclic.Mixed

theorem clear_factor {a b c : Rat} (he : a * b = c) {x : Rat} (hx : b * x = 1) :
    a = c * x := by rw [← he, Rat.mul_assoc, hx, Rat.mul_one]

private theorem flag_scale {a g t e : Nat}
    (h : a * 2^e * Bounds.odd g = t * 2^(tri g)) :
    (a : Rat) = (t : Rat) * (q e * recip g) := by
  have hh := congrArg (fun n : Nat => (n : Rat)) h
  simp only [Rat.natCast_mul] at hh
  rw [Rat.mul_assoc] at hh
  have hf : ((2^e : Nat) : Rat) * (Bounds.odd g : Rat) *
      (q e * (q (tri g) * recip g)) = 1 := by
    have := odd_clear g
    have := q_clear e
    grind
  have he := clear_factor hh hf
  have hq := q_clear (tri g)
  grind

private theorem term_scale {a h k t u e : Nat}
    (hh : a * 2^e * Bounds.odd h * Bounds.odd k = t * u * 2^(tri h) * 2^(tri k)) :
    (a : Rat) = (t : Rat) * ((u : Rat) * q e * (recip h * recip k)) := by
  have he := congrArg (fun n : Nat => (n : Rat)) hh
  simp only [Rat.natCast_mul] at he
  rw [Rat.mul_assoc, Rat.mul_assoc] at he
  have hf : ((2^e : Nat) : Rat) * ((Bounds.odd h : Rat) * (Bounds.odd k : Rat)) *
      (q e * ((q (tri h) * recip h) * (q (tri k) * recip k))) = 1 := by
    have := odd_clear h
    have := odd_clear k
    have := q_clear e
    grind
  have hv := clear_factor he hf
  have := q_clear (tri h)
  have := q_clear (tri k)
  grind

private theorem mean_clear (k r c : Nat) :
    ((2^(r*c)+(2^k-1)*Bounds.hit r c : Nat) : Rat) * q (k+r*c) = factor k r c := by
  rw [Rat.natCast_add, Rat.natCast_mul, cast_minus (show 1 ≤ 2^k from Nat.two_pow_pos _),
    Rat.natCast_ofNat, q_add, factor, ← hit_clear]
  have := q_clear k
  have := q_clear (r*c)
  grind

def cell (s d p v t : Nat) (top : Bool) : Rat :=
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  q (h*k) * (recip h * recip k) * (if top then factor k r c else 1)

theorem cell_clear {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24)
    (ht : t ≤ 6) (top : Bool) :
    (Mixed.term s d p v t top : Rat) = (Mixed.common d : Rat) * cell s d p v t top := by
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  have hx := Mixed.evaluated (p := p) d hs hv ht
  cases top with
  | false =>
    have hh : Mixed.term s d p v t false * 2^(h*k) * Bounds.odd h * Bounds.odd k =
        Mixed.common d * 1 * 2^(tri h) * 2^(tri k) := by rw [Nat.mul_one]; exact hx.2
    rw [term_scale hh, Rat.natCast_ofNat, Rat.one_mul]
    simp only [cell, Bool.false_eq_true, ↓reduceIte, Rat.mul_one]
    rfl
  | true =>
    have hh : Mixed.term s d p v t true * 2^(h*k+k+r*c) * Bounds.odd h * Bounds.odd k =
        Mixed.common d * (2^(r*c)+(2^k-1)*Bounds.hit r c) * 2^(tri h) * 2^(tri k) := hx.1
    rw [term_scale hh, Nat.add_assoc, q_add]
    change _ = (Mixed.common d : Rat) * (q (h*k) * (recip h * recip k) * factor k r c)
    rw [← mean_clear]
    grind

def offset (i : Nat) := (i : Int) - 6

def flag (s d i j : Nat) : Rat :=
  gauss (1-(s : Int)) (offset i) * gauss (1-(s : Int)) (offset j) * recip (d+j-i)

theorem flag_clear {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) :
    (Mixed.wt s d i j : Rat) = (Mixed.amplitude d : Rat) * flag s d i j := by
  have e (m : Nat) (hm : m ≤ 12) :
      Mixed.energy s m = (offset m * (offset m + (1 - (s : Int)))).toNat := by
    have h := (Mixed.energy_exact hs hm).1
    unfold offset
    rw [← Int.add_sub_assoc, ← h, Int.toNat_natCast]
  rw [flag_scale (Mixed.wt_exact hs hi hj d), q_add, e i hi, e j hj]
  rfl


open Dicyclic.Bounds

def R (n : Nat) (f : Nat → Rat) := sum (List.range n) f

theorem R_zero (f : Nat → Rat) : R 0 f = 0 := rfl

theorem R_step (n : Nat) (f : Nat → Rat) : R (n+1) f = R n f + f n := by
  unfold R
  rw [List.range_succ]
  induction List.range n with
  | nil => simp only [sum, List.nil_append, Rat.zero_add, Rat.add_zero]
  | cons i xs ih => simp only [List.cons_append, sum]; rw [ih, Rat.add_assoc]

theorem R_cast (n : Nat) (f : Nat → Nat) :
    (Bounds.sigma n f : Rat) = R n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rw [R_zero, Bounds.sigma]; decide +kernel
  | succ n ih => rw [R_step, Bounds.sigma, Rat.natCast_add, ih]

theorem R_ext (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) : R n f = R n g := by
  apply Rat.le_antisymm
  · exact sum_mono _ fun i hi => by rw [h i (List.mem_range.mp hi)]; exact Rat.le_refl
  · exact sum_mono _ fun i hi => by rw [h i (List.mem_range.mp hi)]; exact Rat.le_refl

theorem R_add (n : Nat) (f g : Nat → Rat) :
    R n (fun i => f i + g i) = R n f + R n g := by
  induction n with
  | zero => simp only [R_zero, Rat.add_zero]
  | succ n ih => rw [R_step, R_step, R_step, ih]; grind

theorem R_left (n : Nat) (a : Rat) (f : Nat → Rat) :
    R n (fun i => a * f i) = a * R n f := sum_left _ _ _

theorem R_right (n : Nat) (a : Rat) (f : Nat → Rat) :
    R n (fun i => f i * a) = R n f * a := sum_right _ _ _

theorem R_nil (n : Nat) : R n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R_step, ih, Rat.add_zero]

theorem R_swap (n m : Nat) (f : Nat → Nat → Rat) :
    R n (fun i => R m (fun j => f i j)) = R m (fun j => R n (fun i => f i j)) := by
  induction n with
  | zero => simp only [R_zero, R_nil]
  | succ n ih =>
    rw [R_step,ih]
    simp only [R_step (n := n), R_add]

theorem R_pad {n m : Nat} (h : n ≤ m) (f : Nat → Rat) :
    R n f = R m (fun i => if i < n then f i else 0) := by
  induction h with
  | refl => exact R_ext n fun i hi => by simp [hi]
  | @step m h ih => rw [R_step, ite_eq_right (Nat.not_lt_of_ge h), Rat.add_zero]; exact ih

theorem R_delta {n k : Nat} (h : k < n) (f : Nat → Rat) :
    R n (fun j => if j = k then f j else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [R_step]
    by_cases h0 : n = k
    · subst n
      rw [ite_eq_left rfl]
      have hz : R k (fun j => if j = k then f j else 0) = R k (fun _ => 0) :=
        R_ext k fun j hj => by rw [ite_eq_right (by omega)]
      rw [hz, R_nil, Rat.zero_add]
    · rw [ite_eq_right h0, ih (by omega), Rat.add_zero]

private theorem group_pair (f : Nat → Nat → Rat) (p : Nat) (hp : p < 25) :
    R 13 (fun i => R 13 (fun j => if p = i+j then f i j else 0)) =
      R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0) := by
  rw [R_pad (show 13 ≤ 25 by decide), R_pad (show p+1 ≤ 25 by omega)]
  apply R_ext; intro i hi
  by_cases ha : i ≤ 12 ∧ i ≤ p ∧ p-i ≤ 12
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have hx : R 13 (fun j => if p = i+j then f i j else 0) =
        R 13 (fun j => if j = p-i then f i j else 0) := by
      apply R_ext; intro j _
      split <;> split <;> first | rfl | omega
    rw [hx, R_delta (by omega)]
  · by_cases he : i < 13
    · have hx : R 13 (fun j => if p = i+j then f i j else 0) = R 13 (fun _ => 0) :=
        R_ext 13 fun j hj => by rw [ite_eq_right (by omega)]
      rw [hx, R_nil, ite_eq_left he]
      split <;> first | rfl | split <;> first | rfl | omega
    · rw [ite_eq_right he]
      split <;> first | rfl | split <;> first | rfl | omega

theorem convolution (f : Nat → Nat → Rat) :
    R 13 (fun i => R 13 (fun j => f i j)) =
    R 25 (fun p => R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)) := by
  calc
    _ = R 13 (fun i => R 13 fun j => R 25 fun p => if p = i+j then f i j else 0) := by
      apply R_ext; intro i hi
      apply R_ext; intro j hj
      exact (R_delta (show i+j < 25 by omega) (fun _ => f i j)).symm
    _ = R 13 (fun i => R 25 fun p => R 13 fun j => if p = i+j then f i j else 0) :=
      R_ext _ fun i _ => R_swap _ _ _
    _ = _ := by rw [R_swap]; exact R_ext _ (group_pair f)

theorem signed_align (f : Int → Rat) :
    sum (signed 6) f = R 13 (fun i => f (offset i)) := by
  rw [show signed 6 = [6,-6,5,-5,4,-4,3,-3,2,-2,1,-1,0] by decide +kernel]
  unfold R
  rw [show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by decide +kernel]
  simp only [sum, offset]
  grind

theorem unsigned_align (f : Nat → Rat) : sum (unsigned 6) f = R 7 f := by
  rw [show unsigned 6 = [6,5,4,3,2,1,0] by decide +kernel]
  unfold R
  rw [show List.range 7 = [0,1,2,3,4,5,6] by decide +kernel]
  simp only [sum]
  grind


def pair (p : Nat) (f : Nat → Nat → Rat) :=
  R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)

private theorem pair_swap (p m : Nat) (f : Nat → Nat → Nat → Rat) :
    pair p (fun i u => R m (fun j => f i u j)) =
      R m (fun j => pair p fun i u => f i u j) := by
  unfold pair
  rw [R_swap m]
  apply R_ext; intro i _
  by_cases h : i ≤ 12 ∧ p-i ≤ 12
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, R_nil]

theorem box_groups (f : Kernel) :
    box 6 f = R 25 (fun p => R 25 (fun v =>
      pair p (fun i u => pair v (fun j w => R 7 fun b =>
        f (offset i) (offset j) (offset u) (offset w) b)))) := by
  let g := fun i j u w => R 7 fun b => f (offset i) (offset j) (offset u) (offset w) b
  have hx : box 6 f =
      R 13 (fun i => R 13 fun u => R 13 fun j => R 13 fun w => g i j u w) := by
    simp only [box, signed_align, unsigned_align, g]
    apply R_ext; intro i _
    rw [R_swap]
  rw [hx, convolution]
  apply R_ext; intro p _
  rw [← pair_swap]
  unfold pair
  apply R_ext; intro i _
  split
  · exact convolution _
  · rfl

open Dicyclic.Mixed

def admissible (d i j u w : Nat) := i ≤ d+j ∧ u ≤ d+w
instance (d i j u w : Nat) : Decidable (admissible d i j u w) := by
  unfold admissible; infer_instance

def unitCell (s d p v i j u w : Nat) (top : Bool) :=
  if admissible d i j u w then
    flag s d i j * flag s d u w * R 7 (fun b => cell s d p v b top)
  else 0

private theorem center_one {s i j u w b d : Nat} (hs : s ≤ 1)
    (ha : admissible d i j u w) (top : Bool) :
    (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b =
      flag s d i j * flag s d u w * cell s d (i+u) (j+w) b top := by
  let p := centered s d hs
  have hi : p.ok (offset i) (offset j) ∧ p.ok (offset u) (offset w) := by
    unfold Params.ok offset p centered
    dsimp
    unfold admissible at ha
    omega
  let h := b + (j+w-(12+s))
  let k := b + (12+s-(j+w))
  have hh : p.h (offset j) (offset w) b = h := by
    unfold Params.h offset p h centered; dsimp; omega
  have hk : p.k (offset j) (offset w) b = k := by
    unfold Params.k offset p k centered; dsimp; omega
  have hg (a z : Nat) : p.gap (offset a) (offset z) = d+z-a := by
    unfold Params.gap offset p centered; dsimp; omega
  have hr : p.rows (offset i) (offset j) (offset u) (offset w) b =
      h+2*d+12+s-(i+u) := by
    unfold Params.rows
    rw [hg,hg,hk]
    unfold h k
    unfold admissible at ha
    omega
  have hc : p.cols (offset j) (offset w) b = h+2*d := by
    unfold Params.cols
    rw [hh]
    rfl
  have hf : p.F (offset i) (offset j) (offset u) (offset w) b =
      factor k (h+2*d+12+s-(i+u)) (h+2*d) := by
    unfold Params.F
    rw [hr,hc,hk]
  change p.kernel _ _ _ _ _ _ = _
  have hA : p.A = 1-(s:Int) := rfl
  have hC : p.C = 1-(s:Int) := by simp only [Params.C, p, centered, Int.natCast_zero, Int.sub_zero]
  unfold Params.kernel Params.mass Params.bare flag cell
  rw [ite_eq_left hi, hh,hk,hg,hg,hf,hA,hC]
  dsimp only [h,k]
  cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

theorem center_group {s p v i j u w d : Nat} (hs : s ≤ 1)
    (hp : i+u = p) (hv : j+w = v) (top : Bool) :
    (R 7 fun b => (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b) =
      unitCell s d p v i j u w top := by
  subst p v
  unfold unitCell
  split
  next h =>
    rw [← R_left]
    exact R_ext _ fun b _ => center_one hs h top
  next h =>
    have hx : ¬ ((centered s d hs).ok (offset i) (offset j) ∧
        (centered s d hs).ok (offset u) (offset w)) := by
      unfold Params.ok offset centered
      dsimp
      unfold admissible at h; omega
    cases top <;> simp only [Params.kernel, Params.mass, ite_eq_right hx, Rat.zero_mul,
      Bool.false_eq_true, ↓reduceIte, R_nil]


open Dicyclic.Mixed Dicyclic.Bounds

theorem cast_cell_sum {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) :
    (Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Rat) =
      (Mixed.common d : Rat) * R 7 (fun b => cell s d p v b top) := by
  rw [R_cast, ← R_left]
  exact R_ext _ fun b hb => cell_clear d hs hv (by omega) top

private theorem scaled_block {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) :
    ((Mixed.block s d p v * Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Nat) : Rat) =
    (scaleD d : Rat) * pair p (fun i u =>
      pair v (fun j w => R 7 fun b =>
        (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b)) := by
  rw [Rat.natCast_mul, cast_cell_sum hs hv, Mixed.block, R_cast]
  unfold pair
  rw [← R_right, ← R_left (p+1)]
  apply R_ext; intro i hip
  split
  next hi =>
    rw [R_cast, ← R_right, ← R_left (v+1)]
    apply R_ext; intro j hjv
    have hx := center_group (d := d) hs (show i+(p-i) = p by omega) (show j+(v-j) = v by omega) top
    by_cases hj : j ≤ 12 ∧ v-j ≤ 12
    · simp only [ite_eq_left hj, hx]
      unfold unitCell
      by_cases ha : admissible d i j (p-i) (v-j)
      · have hall : j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) :=
          ⟨hj.1,hj.2,ha⟩
        rw [ite_eq_left hall, ite_eq_left ha, Rat.natCast_mul, flag_clear hs hi.1 hj.1,
          flag_clear hs hi.2 hj.2, scaleD, Rat.natCast_mul, Rat.natCast_mul]
        grind
      · have hall : ¬(j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j)) :=
          fun h => ha h.2.2
        rw [ite_eq_right hall, ite_eq_right ha, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
    · have hall : ¬(j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j)) :=
        fun h => hj ⟨h.1,h.2.1⟩
      rw [ite_eq_right hall, ite_eq_right hj, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
  next => rw [Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]

/-- The checked integer sums use grouped coordinates. This identity
regroups the actual five-dimensional rational box for either numerator
or denominator, without any bound on d. -/
theorem series_clear {s : Nat} (hs : s ≤ 1) (d : Nat) (top : Bool) :
    (Mixed.series s d top : Rat) =
      (scaleD d : Rat) * (centered s d hs).partialSum top 6 := by
  rw [Mixed.series, R_cast, Params.partialSum, box_groups, ← R_left]
  apply R_ext; intro p _
  rw [R_cast, ← R_left]
  exact R_ext _ fun v hv => scaled_block hs (by omega) d p top

theorem error_clear (d : Nat) :
    (Mixed.errorD d : Rat) = (scaleD d : Rat) * Tails.tail 6 := by
  have hh := congrArg (fun z : Nat => (z : Rat)) (Mixed.tail_scaled d)
  simp only [Rat.natCast_mul] at hh
  have he := clear_factor hh (q_clear 49)
  rw [he]
  have h : ((512 : Nat) : Rat) * ((432*2^7+81 : Nat) : Rat) * q 49 = Tails.tail 6 :=
    by decide +kernel
  rw [← h]
  grind


open Dicyclic.Mixed

private theorem clear_gap {a b c d x : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : 1000000 * ((x*c) * (x*b)) + 17 * ((x*b) * (x*d)) < 1000000 * ((x*a) * (x*d))) :
    c/d + 17/1000000 < a/b := by
  have xx : 0 ≤ x*x := by
    cases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with
    | inl hp => exact Rat.mul_nonneg hp hp
    | inr hp =>
      have hn : 0 ≤ -x := by grind
      have := Rat.mul_nonneg hn hn
      grind
  have ht : c*b + (17/1000000)*(b*d) < a*d := by
    apply Rat.lt_of_mul_lt_mul_right _ xx
    grind
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hd)
  have := Rat.div_mul_cancel (a := c) (Rat.ne_of_gt hd)
  grind

theorem finite_gap {d : Nat} (h : Mixed.gap d) :
    (odd d).upper 6 + 17/1000000 < (even d).lower 6 := by
  unfold Mixed.gap at h
  dsimp only at h
  have hc := Rat.natCast_lt_natCast.mpr h
  simp only [Rat.natCast_add,Rat.natCast_mul,show (10:Nat)^6 = 1000000 by decide,
    Rat.natCast_ofNat,series_clear (s := 0) (by decide),series_clear (s := 1) (by decide),
    error_clear] at hc
  have h0 := (even d).denom_pos 6
  have h1 := (odd d).denom_pos 6
  have ht := tail_pos 6
  have hbb : 0 < (even d).partialSum false 6 + Tails.tail 6 := by grind
  unfold Params.lower Params.upper
  apply clear_gap (x := (Mixed.scaleD d : Rat)) hbb h1
  unfold even odd
  simp only [Rat.mul_add] at hc ⊢
  exact hc

/-- The sole input is exactly the existing kernel certificate
`Dicyclic.Mixed.verified`. The conclusion concerns the infinite positive
series for every even multiplicity, including d > 32. -/
theorem all_even (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (d : Nat) :
    ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) :=
  transfer d (finite_gap (verified (min d 32) (Nat.min_le_right _ _)))

end Dicyclic.Tails

end
section -- MatrixHit

/-!
Matrix probabilities used by the positive series. Vectors and matrices are
nested finite tuples of binary coordinates and columns. Their counting
functionals enumerate all choices recursively. The derived column recurrence
is identified with the integer algorithm and then with the normalized factor
in the summands.
-/

namespace Dicyclic.MatrixHit

set_option maxHeartbeats 600000
open Classical

/-- Binary column space, with the first coordinate exposed. -/
@[reducible] def V : Nat → Type
  | 0 => Unit
  | n+1 => Bool × V n

def zero : (n : Nat) → V n
  | 0 => ()
  | n+1 => (false, zero n)

def add : (n : Nat) → V n → V n → V n
  | 0, _, _ => ()
  | n+1, u, v => (u.1 ^^ v.1, add n u.2 v.2)

theorem add_zero (n : Nat) (v : V n) : add n v (zero n) = v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih => simp [zero, add, ih] <;> rfl

theorem add_self (n : Nat) (v : V n) : add n v v = zero n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zero, add, ih] <;> rfl

theorem add_comm (n : Nat) (u v : V n) : add n u v = add n v u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add, add, ih]; cases u.1 <;> cases v.1 <;> rfl

theorem add_assoc (n : Nat) (u v w : V n) :
    add n (add n u v) w = add n u (add n v w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [add, ih]
    cases u.1 <;> cases v.1 <;> cases w.1 <;> rfl

theorem add_twice (n : Nat) (u v : V n) : add n (add n u v) v = u := by
  rw [add_assoc,add_self,add_zero]

theorem eq_iff (n : Nat) (u v : V n) : add n u v = zero n ↔ u = v := by
  constructor
  · intro h
    rw [← add_twice n u v, h, add_comm, add_zero]
  · intro h; subst v; exact add_self _ _

/-- All coordinate choices contribute once. -/
def vectors : (n : Nat) → (V n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => vectors n (fun v => f (false,v)) + vectors n (fun v => f (true,v))

theorem vectors_const (n c : Nat) : vectors n (fun _ => c) = 2^n * c := by
  induction n with
  | zero => simp [vectors]
  | succ n ih => rw [vectors, ih, Nat.pow_succ]; grind

theorem vectors_add (n : Nat) (f g : V n → Nat) :
    vectors n (fun v => f v + g v) = vectors n f + vectors n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vectors, ih]; omega

theorem vectors_scale (n a : Nat) (f : V n → Nat) :
    vectors n (fun v => a * f v) = a * vectors n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vectors, ih, Nat.mul_add]

private theorem add_congr {a b c d : Nat} (ha : a = b) (hc : c = d) :
    a+c = b+d := by rw [ha,hc]

theorem vectors_translation (n : Nat) (u : V n) (f : V n → Nat) :
    vectors n (fun v => f (add n v u)) = vectors n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vectors, vectors]
    obtain ⟨b,u⟩ := u
    cases b
    · exact add_congr (ih u (fun v => f (false,v))) (ih u (fun v => f (true,v)))
    · rw [Nat.add_comm]
      exact add_congr (ih u (fun v => f (false,v))) (ih u (fun v => f (true,v)))

theorem vectors_single (n : Nat) (u : V n) (a : Nat) :
    vectors n (fun v => if v = u then a else 0) = a := by
  induction n with
  | zero => cases u; rw [vectors, ite_eq_left (by rfl)]
  | succ n ih =>
    obtain ⟨b,u⟩ := u
    rw [vectors]
    have e (c d : Bool) (x y : V n) :
        ((c,x) : V (n+1)) = (d,y) ↔ c=d ∧ x=y := Prod.mk.injEq .. |>.to_iff
    cases b <;> simp [e,ih,vectors_const]


/-- A quotient by the line generated by a nonzero column. -/
structure Projection (n : Nat) (x : V (n+1)) where
  map : V (n+1) → V n
  linear : ∀ u v, map (add (n+1) u v) = add n (map u) (map v)
  ker : ∀ u, map u = zero n ↔ u = zero (n+1) ∨ u = x
  scale : ∀ f, vectors (n+1) (fun u => f (map u)) = 2 * vectors n f

def first (n : Nat) (x : V n) : Projection n (true,x) where
  map u := if u.1 then add n u.2 x else u.2
  linear := by
    rintro ⟨a,u⟩ ⟨b,v⟩
    cases a <;> cases b <;> simp only [add, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · rw [add_assoc]
    · rw [add_assoc, add_assoc, add_comm n x]
    · rw [add_assoc n u x, add_comm n x, add_twice]
  ker := by
    rintro ⟨b,v⟩
    rw [zero]
    cases b <;> simp [eq_iff]
  scale := by
    intro f
    rw [vectors]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [vectors_translation]
    exact (Nat.two_mul _).symm

def later (n : Nat) {x : V (n+1)} (p : Projection n x) : Projection (n+1) (false,x) where
  map u := (u.1,p.map u.2)
  linear := by
    intro u v
    change (u.1 ^^ v.1, p.map (add (n+1) u.2 v.2)) = (u.1 ^^ v.1, add n (p.map u.2) (p.map v.2))
    rw [p.linear]
  ker := by
    rintro ⟨b,v⟩
    change (b, p.map v) = (false, zero n) ↔ (b,v) = (false, zero (n+1)) ∨ (b,v) = (false,x)
    cases b <;> simp [p.ker]
  scale := by
    intro f
    rw [vectors, vectors.eq_2 n f]
    have h0 := p.scale (fun v => f (false,v))
    have h1 := p.scale (fun v => f (true,v))
    exact Eq.trans (congr (congrArg Nat.add h0) h1) (Nat.mul_add ..).symm

theorem projection (n : Nat) (x : V (n+1)) (hx : x ≠ zero (n+1)) :
    Nonempty (Projection n x) := by
  induction n with
  | zero =>
    obtain ⟨b,x⟩ := x
    cases x
    cases b
    · exact False.elim (hx rfl)
    · exact ⟨first _ _⟩
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    cases b
    · obtain ⟨p⟩ := ih x (by intro h; apply hx; rw [h]; rfl)
      exact ⟨later n p⟩
    · exact ⟨first _ _⟩

theorem project_eq {n : Nat} {x : V (n+1)} (p : Projection n x) (u v : V (n+1)) :
    p.map u = p.map v ↔ u = v ∨ add (n+1) u x = v := by
  rw [← eq_iff, ← p.linear, p.ker, eq_iff]
  have h : add (n+1) (add (n+1) u v) u = v := by
    rw [add_comm _ u v, add_twice]
  constructor
  · rintro (h0|h0)
    · exact Or.inl h0
    · right; rw [← h0, add_comm _ u, h]
  · rintro (h0|h0)
    · exact Or.inl h0
    · right; rw [← h0, ← add_assoc, add_self, add_comm, add_zero]


/-- A matrix is a tuple of columns. Multiplication chooses exactly the
columns with coefficient one and adds them over the binary field. -/
@[reducible] def Mat (r : Nat) : Nat → Type
  | 0 => Unit
  | c+1 => V r × Mat r c

def act (r : Nat) : (c : Nat) → Mat r c → V c → V r
  | 0, _, _ => zero r
  | c+1, m, z =>
    if z.1 then add r (act r c m.2 z.2) m.1 else act r c m.2 z.2

def spans (r c : Nat) (m : Mat r c) (y : V r) := ∃ z, act r c m z = y

theorem act_zero (r c : Nat) (m : Mat r c) : act r c m (zero c) = zero r := by
  induction c with
  | zero => rfl
  | succ c ih => rw [zero, act]; exact ih m.2

theorem spans_zero (r c : Nat) (m : Mat r c) : spans r c m (zero r) :=
  ⟨_,act_zero r c m⟩

theorem zero_column (r c : Nat) (m : Mat r c) (y : V r) :
    spans r (c+1) (zero r,m) y ↔ spans r c m y := by
  constructor
  · rintro ⟨⟨b,z⟩,h⟩
    refine ⟨z,?_⟩
    cases b <;> simpa [act,add_zero] using h
  · rintro ⟨z,h⟩
    exact ⟨(false,z),h⟩

theorem target_column (r c : Nat) (m : Mat r c) (y : V r) :
    spans r (c+1) (y,m) y := by
  refine ⟨(true,zero c),?_⟩
  change add r (act r c m (zero c)) y = y
  rw [act_zero, add_comm, add_zero]

def mapCols (r s : Nat) (f : V r → V s) : (c : Nat) → Mat r c → Mat s c
  | 0, _ => ()
  | c+1, m => (f m.1, mapCols r s f c m.2)

theorem act_map {n : Nat} {x : V (n+1)} (p : Projection n x) (c : Nat)
    (m : Mat (n+1) c) (z : V c) :
    act n c (mapCols (n+1) n p.map c m) z = p.map (act (n+1) c m z) := by
  induction c with
  | zero => exact ((p.ker _).mpr (Or.inl rfl)).symm
  | succ c ih =>
    obtain ⟨b,z⟩ := z
    cases b
    · exact ih m.2 z
    · change add n (act n c (mapCols (n+1) n p.map c m.2) z) (p.map m.1) =
        p.map (add (n+1) (act (n+1) c m.2 z) m.1)
      rw [ih,p.linear]

theorem other_column {n : Nat} {x : V (n+1)} (p : Projection n x) (c : Nat)
    (m : Mat (n+1) c) (y : V (n+1)) :
    spans (n+1) (c+1) (x,m) y ↔ spans n c (mapCols (n+1) n p.map c m) (p.map y) := by
  constructor
  · rintro ⟨⟨b,z⟩,h⟩
    refine ⟨z,?_⟩
    rw [act_map, project_eq]
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨z,h⟩
    rw [act_map, project_eq] at h
    cases h with
    | inl h => exact ⟨(false,z),h⟩
    | inr h => exact ⟨(true,z),h⟩

def matrices (r : Nat) : (c : Nat) → (Mat r c → Nat) → Nat
  | 0, f => f ()
  | c+1, f => vectors r (fun u => matrices r c (fun m => f (u,m)))

theorem matrices_const (r c a : Nat) : matrices r c (fun _ => a) = 2^(r*c)*a := by
  induction c with
  | zero => simp [matrices]
  | succ c ih =>
    rw [matrices]
    simp only [ih,vectors_const]
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (2^r),Nat.mul_assoc]

theorem matrices_proj {n : Nat} {x : V (n+1)} (p : Projection n x) (c : Nat)
    (f : Mat n c → Nat) :
    matrices (n+1) c (fun m => f (mapCols (n+1) n p.map c m)) =
      2^c * matrices n c f := by
  induction c with
  | zero => simp [matrices,mapCols]
  | succ c ih =>
    rw [matrices, matrices.eq_2 n c f]
    have h (u : V (n+1)) :
        matrices (n+1) c (fun m => f (mapCols (n+1) n p.map (c+1) (u,m))) =
        2^c * matrices n c (fun m => f (p.map u,m)) := ih (fun m => f (p.map u,m))
    simp only [h, vectors_scale]
    rw [p.scale (fun u => matrices n c (fun m => f (u,m))), Nat.pow_succ, Nat.mul_assoc]


noncomputable def single (n : Nat) (x : V n) (a : Nat) (v : V n) := if v = x then a else 0

theorem single_count (n : Nat) (x : V n) (a : Nat) : vectors n (single n x a) = a :=
  vectors_single n x a

/-- Split the column sum using the two exceptional vectors. -/
theorem vectors_two (n : Nat) {x y : V (n+1)} (hne : x ≠ y)
    (f : V (n+1) → Nat) (a b c : Nat) (ha : f x = a) (hb : f y = b)
    (hc : ∀ z, z ≠ x → z ≠ y → f z = c) :
    vectors (n+1) f = a+b+(2^(n+1)-2)*c := by
  have h (z : V (n+1)) :
      f z + (single (n+1) x c z + single (n+1) y c z) =
      c + (single (n+1) x a z + single (n+1) y b z) := by
    unfold single
    by_cases h0 : z = x
    · subst z; simp [ha,hne,Nat.add_comm]
    by_cases h1 : z = y
    · subst z; simp [hb,h0,Nat.add_comm]
    · simp [hc z h0 h1,h0,h1]
  have hd := congrArg (vectors (n+1)) (funext h)
  simp only [vectors_add, vectors_const] at hd
  have h1 := single_count (n+1) x c
  have h2 := single_count (n+1) y c
  have h3 := single_count (n+1) x a
  have h4 := single_count (n+1) y b
  rw [h1,h2,h3,h4] at hd
  have hp : 2 ≤ 2^(n+1) := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ n+1 by omega)
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right c hp
  omega

noncomputable def hits (r c : Nat) (y : V r) :=
  matrices r c (fun m => if spans r c m y then 1 else 0)

theorem hits_zero (r c : Nat) : hits r c (zero r) = 2^(r*c) := by
  simp only [hits, spans_zero, ↓reduceIte, matrices_const, Nat.mul_one]

/-- Actual cardinality of the matrices whose image contains the fixed
nonzero target. Quotienting the other columns gives 2^c lifts. -/
theorem hits_count (r c : Nat) (y : V r) (hy : y ≠ zero r) :
    hits r c y = Bounds.hit r c := by
  induction c generalizing r with
  | zero =>
    have he : ¬spans r 0 () y := fun ⟨_,h⟩ => hy h.symm
    unfold hits
    rw [matrices,ite_eq_right he]
    cases r <;> rfl
  | succ c ih =>
    cases r with
    | zero => cases y; exact False.elim (hy rfl)
    | succ r =>
      let f (x : V (r+1)) := matrices (r+1) c (fun m =>
        if spans (r+1) (c+1) (x,m) y then 1 else 0)
      have ha : f (zero (r+1)) = Bounds.hit (r+1) c := by
        apply Eq.trans _ (ih (r+1) y hy)
        unfold f hits
        apply congrArg (matrices (r+1) c)
        funext m
        rw [zero_column]
      have hb : f y = 2^((r+1)*c) := by
        have H : f y = matrices (r+1) c (fun _ => 1) := by
          unfold f
          apply congrArg (matrices (r+1) c)
          funext m
          rw [ite_eq_left (target_column (r+1) c m y)]
        rw [H, matrices_const, Nat.mul_one]
      have hc (x : V (r+1)) (hx : x ≠ zero (r+1)) (hxy : x ≠ y) :
          f x = 2^c * Bounds.hit r c := by
        obtain ⟨p⟩ := projection r x hx
        have hne : p.map y ≠ zero r := fun h => (p.ker y |>.mp h).elim hy (Ne.symm hxy)
        have eq (m : Mat (r+1) c) :
            (if spans (r+1) (c+1) (x,m) y then 1 else 0) =
              if spans r c (mapCols (r+1) r p.map c m) (p.map y) then 1 else 0 := by
          simp only [other_column p]
        unfold f
        simp only [eq]
        rw [matrices_proj p c (fun m => if spans r c m (p.map y) then 1 else 0)]
        exact congrArg (fun z => 2^c * z) (ih r (p.map y) hne)
      change vectors (r+1) f = _
      rw [vectors_two r (Ne.symm hy) f _ _ _ ha hb hc, Bounds.hit, Nat.mul_assoc]

/-- Normalization by the cardinality of the full matrix space. -/
theorem probability_exact (r c : Nat) (y : V r) (hy : y ≠ zero r) :
    (hits r c y : Rat) / (matrices r c (fun _ => 1) : Rat) = Tails.probability r c := by
  rw [matrices_const, Nat.mul_one, hits_count r c y hy, ← Tails.hit_clear, Rat.div_def]
  have h : ((2^(r*c) : Nat) : Rat)⁻¹ = Tails.q (r*c) := by
    have hp : ((2^(r*c) : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _))
    have he := Rat.inv_mul_cancel _ hp
    have hq := Tails.q_clear (r*c)
    grind
  rw [h]


/-- Concatenate a vector of l constrained coordinates and a vector
of k target coordinates. Tuples expose the newest coordinate first. -/
def join (l : Nat) : (k : Nat) → V l → V k → V (l+k)
  | 0, w, _ => w
  | k+1, w, u => (u.1, join l k w u.2)

theorem join_zero (l k : Nat) : join l k (zero l) (zero k) = zero (l+k) := by
  induction k with
  | zero => rfl
  | succ k ih => change (false, join l k (zero l) (zero k)) = (false,zero (l+k)); rw [ih]

theorem join_add (l k : Nat) (w w' : V l) (u u' : V k) :
    add (l+k) (join l k w u) (join l k w' u') =
      join l k (add l w w') (add k u u') := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (u.1 ^^ u'.1,add (l+k) (join l k w u.2) (join l k w' u'.2)) =
      (u.1 ^^ u'.1,join l k (add l w w') (add k u.2 u'.2))
    rw [ih]

theorem join_inj (l k : Nat) (w w' : V l) (u u' : V k) :
    join l k w u = join l k w' u' ↔ w = w' ∧ u = u' := by
  induction k with
  | zero => cases u; cases u'; rw [join,join]; simp
  | succ k ih =>
    obtain ⟨a,u⟩ := u
    obtain ⟨b,u'⟩ := u'
    change (a,join l k w u) = (b,join l k w' u') ↔ w = w' ∧ (a,u) = (b,u')
    simp only [Prod.mk.injEq, ih]; grind

theorem vectors_join (l k : Nat) (f : V (l+k) → Nat) :
    vectors (l+k) f = vectors k (fun u => vectors l (fun w => f (join l k w u))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change vectors (l+k+1) f = _
    rw [vectors, vectors.eq_2 k]
    exact congr (congrArg Nat.add (ih (fun v => f (false,v)))) (ih (fun v => f (true,v)))

theorem vectors_swap (l k : Nat) (f : V l → V k → Nat) :
    vectors l (fun u => vectors k (fun v => f u v)) =
    vectors k (fun v => vectors l (fun u => f u v)) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [vectors.eq_2 l, vectors_add, ih]

theorem matrices_swap (r c k : Nat) (f : Mat r c → V k → Nat) :
    matrices r c (fun m => vectors k (fun v => f m v)) =
    vectors k (fun v => matrices r c (fun m => f m v)) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [matrices]
    simp only [ih]
    rw [vectors_swap]
    rfl

def stack (l k : Nat) : (c : Nat) → Mat l c → Mat k c → Mat (l+k) c
  | 0, _, _ => ()
  | c+1, m, t => (join l k m.1 t.1, stack l k c m.2 t.2)

theorem matrices_stack (l k c : Nat) (f : Mat (l+k) c → Nat) :
    matrices (l+k) c f =
      matrices k c (fun t => matrices l c (fun m => f (stack l k c m t))) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [matrices, vectors_join, matrices.eq_2 k]
    apply congrArg (vectors k)
    funext u
    rw [← show (matrices k c fun t => vectors l fun w =>
        matrices l c (fun m => f (stack l k (c+1) (w,m) (u,t)))) =
        matrices k c (fun t => matrices l (c+1) (fun m => f (stack l k (c+1) m (u,t)))) by rfl,
      matrices_swap]
    apply congrArg (vectors l)
    funext w
    exact ih (fun z => f (join l k w u,z))

theorem act_stack (l k c : Nat) (m : Mat l c) (t : Mat k c) (z : V c) :
    act (l+k) c (stack l k c m t) z = join l k (act l c m z) (act k c t z) := by
  induction c with
  | zero => exact (join_zero l k).symm
  | succ c ih =>
    obtain ⟨b,z⟩ := z
    cases b
    · exact ih m.2 t.2 z
    · change add (l+k) (act (l+k) c (stack l k c m.2 t.2) z) (join l k m.1 t.1) =
        join l k (add l (act l c m.2 z) m.1) (add k (act k c t.2 z) t.1)
      rw [ih, join_add]

theorem stack_iff (l k c : Nat) (m : Mat l c) (t : Mat k c) (y : V k) :
    spans (l+k) c (stack l k c m t) (join l k (zero l) y) ↔
      ∃ z, act l c m z = zero l ∧ act k c t z = y := by
  simp only [spans, act_stack, join_inj]


/-- Count triples (y,T,M) with y in the image of T restricted to ker M. -/
noncomputable def restricted (k l c : Nat) :=
  vectors k (fun y => matrices k c (fun t => matrices l c (fun m =>
    if ∃ z, act l c m z = zero l ∧ act k c t z = y then 1 else 0)))

theorem restricted_count (k l c : Nat) :
    restricted k l c = 2^((l+k)*c) + (2^k-1) * Bounds.hit (l+k) c := by
  let f (y : V k) := hits (l+k) c (join l k (zero l) y)
  have hf : restricted k l c = vectors k f := by
    unfold restricted f hits
    apply congrArg (vectors k)
    funext y
    rw [matrices_stack]
    apply congrArg (matrices k c)
    funext t
    apply congrArg (matrices l c)
    funext m
    rw [stack_iff]
  rw [hf]
  let a := 2^((l+k)*c)
  let b := Bounds.hit (l+k) c
  have h (y : V k) : f y + single k (zero k) b y = b + single k (zero k) a y := by
    by_cases hy : y = zero k
    · rw [hy]
      simp only [f, join_zero, hits_zero, single, ↓reduceIte, a, Nat.add_comm]
    · have hv : join l k (zero l) y ≠ zero (l+k) := by
        rw [← join_zero, ne_eq, join_inj]
        exact fun h => hy h.2
      simp only [f, hits_count _ _ _ hv, single, ite_eq_right hy, b]
  have hd := congrArg (vectors k) (funext h)
  simp only [vectors_add, vectors_const, single_count] at hd
  have hh := Nat.mul_le_mul_right b (show 1 ≤ 2^k from Nat.two_pow_pos _)
  change vectors k f = a + (2^k-1)*b
  rw [Nat.sub_mul, Nat.one_mul]
  omega

theorem sample_size (k l c : Nat) :
    vectors k (fun _ => matrices k c (fun _ => matrices l c (fun _ => 1))) =
      2^k * 2^((l+k)*c) := by
  simp only [matrices_const,vectors_const,Nat.mul_one]
  rw [Nat.add_mul, Nat.pow_add, Nat.mul_comm (2^(l*c))]

/-- Exact mean in §6, including k=0, l=0, c=0. The restriction is
formed on actual independent matrices M and T and a uniform target y. -/
theorem factor_exact (k l c : Nat) :
    (restricted k l c : Rat) /
        (vectors k (fun _ => matrices k c (fun _ => matrices l c (fun _ => 1))) : Rat) =
      Tails.factor k (k+l) c := by
  rw [restricted_count,sample_size,Nat.add_comm k l,Tails.factor, ← Tails.hit_clear]
  have he : ((2^k * 2^((l+k)*c) : Nat) : Rat)⁻¹ = Tails.q k * Tails.q ((l+k)*c) := by
    have hp : ((2^k * 2^((l+k)*c) : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
    have hc := Rat.inv_mul_cancel _ hp
    rw [Rat.natCast_mul] at hc ⊢
    have := Tails.q_clear k
    have := Tails.q_clear ((l+k)*c)
    grind
  rw [Rat.div_def, he, Rat.natCast_add, Rat.natCast_mul,
    Tails.cast_minus (show 1 ≤ 2^k from Nat.two_pow_pos _), Rat.natCast_ofNat]
  have := Tails.q_clear k
  have := Tails.q_clear ((l+k)*c)
  grind


/-- The conditional probability is the same function used in every
five-dimensional summand of the tail and interval proofs. -/
theorem cell_exact (p : Tails.Params) (i j u v : Int) (b : Nat) :
    let k := p.k j v b
    let l := p.gap i j + p.gap u v
    let c := p.cols j v b
    (restricted k l c : Rat) /
        (vectors k (fun _ => matrices k c (fun _ => matrices l c (fun _ => 1))) : Rat) =
      p.F i j u v b := by
  dsimp only
  rw [factor_exact, Tails.Params.F, Tails.Params.rows, Nat.add_assoc]

end Dicyclic.MatrixHit

end
section -- Series7

/-!
Transport all four integer certificates to strict bounds on the infinite
positive-series ratios. The two convolutions use the sums of shifted
upper coordinates and flag gaps. The substitution i ↦ j-i is justified
inside the triangular summation domain.
-/

namespace Dicyclic.Tails

set_option maxHeartbeats 600000

private theorem group7 (f : Nat → Nat → Rat) (p : Nat) (hp : p < 29) :
    R 15 (fun i => R 15 (fun j => if p = i+j then f i j else 0)) =
      R (p+1) (fun i => if i ≤ 14 ∧ p-i ≤ 14 then f i (p-i) else 0) := by
  rw [R_pad (show 15 ≤ 29 by decide), R_pad (show p+1 ≤ 29 by omega)]
  apply R_ext; intro i hi
  by_cases ha : i ≤ 14 ∧ i ≤ p ∧ p-i ≤ 14
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have hx : R 15 (fun j => if p = i+j then f i j else 0) =
        R 15 (fun j => if j = p-i then f i j else 0) := by
      apply R_ext; intro j _
      split <;> split <;> first | rfl | omega
    rw [hx, R_delta (by omega)]
  · by_cases he : i < 15
    · have hx : R 15 (fun j => if p = i+j then f i j else 0) = R 15 (fun _ => 0) :=
        R_ext 15 fun j hj => by rw [ite_eq_right (by omega)]
      rw [hx, R_nil, ite_eq_left he]
      split <;> first | rfl | split <;> first | rfl | omega
    · rw [ite_eq_right he]
      split <;> first | rfl | split <;> first | rfl | omega

theorem conv7 (f : Nat → Nat → Rat) :
    R 15 (fun i => R 15 (fun j => f i j)) =
    R 29 (fun p => R (p+1) (fun i => if i ≤ 14 ∧ p-i ≤ 14 then f i (p-i) else 0)) := by
  calc
    _ = R 15 (fun i => R 15 fun j => R 29 fun p => if p = i+j then f i j else 0) := by
      apply R_ext; intro i hi
      apply R_ext; intro j hj
      exact (R_delta (show i+j < 29 by omega) (fun _ => f i j)).symm
    _ = R 15 (fun i => R 29 fun p => R 15 fun j => if p = i+j then f i j else 0) :=
      R_ext _ fun i _ => R_swap _ _ _
    _ = _ := by rw [R_swap]; exact R_ext _ (group7 f)


def offset7 (n : Nat) := (n : Int) - 7

theorem signed_align7 (f : Int → Rat) :
    sum (signed 7) f = R 15 (fun i => f (offset7 i)) := by
  rw [show signed 7 = [7,-7,6,-6,5,-5,4,-4,3,-3,2,-2,1,-1,0] by decide +kernel]
  unfold R
  rw [show List.range 15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] by decide +kernel]
  simp only [sum, offset7]
  grind

theorem unsigned_align7 (f : Nat → Rat) : sum (unsigned 7) f = R 8 f := by
  rw [show unsigned 7 = [7,6,5,4,3,2,1,0] by decide +kernel]
  unfold R
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide +kernel]
  simp only [sum]
  grind

def pair7 (p : Nat) (f : Nat → Nat → Rat) :=
  R (p+1) (fun i => if i ≤ 14 ∧ p-i ≤ 14 then f i (p-i) else 0)

theorem swapConv7 (p m : Nat) (f : Nat → Nat → Nat → Rat) :
    pair7 p (fun i u => R m (fun j => f i u j)) =
      R m (fun j => pair7 p fun i u => f i u j) := by
  unfold pair7
  rw [R_swap m]
  apply R_ext; intro i _
  by_cases h : i ≤ 14 ∧ p-i ≤ 14
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, R_nil]


def params7 (s e : Nat) (hs : s ≤ 1) (he : e ≤ 1) : Params := ⟨s,e,0,hs,he⟩

private theorem flip7 (j : Nat) (hj : j ≤ 14) (f : Nat → Rat) :
    R 15 (fun i => if i ≤ j then f i else 0) =
      R 15 (fun a => if a ≤ j then f (j-a) else 0) := by
  calc
    _ = R 15 (fun i => R 15 fun a => if i+a = j then f i else 0) := by
      apply R_ext; intro i _
      split
      next hi =>
        have h : R 15 (fun a => if i+a = j then f i else 0) =
            R 15 (fun a => if a = j-i then f i else 0) := by
          apply R_ext; intro a _
          split <;> split <;> first | rfl | omega
        rw [h, R_delta (by omega)]
      next hi =>
        have h : R 15 (fun a => if i+a = j then f i else 0) = R 15 (fun _ => 0) :=
          R_ext _ fun a _ => by rw [ite_eq_right (by omega)]
        rw [h,R_nil]
    _ = _ := by
      rw [R_swap]
      apply R_ext; intro a _
      split
      next ha =>
        have h : R 15 (fun i => if i+a = j then f i else 0) =
            R 15 (fun i => if i = j-a then f i else 0) := by
          apply R_ext; intro i _
          split <;> split <;> first | rfl | omega
        rw [h, R_delta (by omega)]
      next ha =>
        have h : R 15 (fun i => if i+a = j then f i else 0) = R 15 (fun _ => 0) :=
          R_ext _ fun a _ => by rw [ite_eq_right (by omega)]
        rw [h,R_nil]

def at7 (p : Params) (top : Bool) (j w i u : Nat) :=
  R 8 fun t => p.kernel top (offset7 i) (offset7 j) (offset7 u) (offset7 w) t

def grouped7 (p : Params) (top : Bool) (j w a b : Nat) :=
  if a ≤ j ∧ b ≤ w then at7 p top j w (j-a) (w-b) else 0

private theorem replace7 {p : Params} (hd : p.d = 0) (top : Bool) {j w : Nat}
    (hj : j ≤ 14) (hw : w ≤ 14) :
    R 15 (fun i => R 15 fun u => at7 p top j w i u) =
      R 15 (fun a => R 15 fun b => grouped7 p top j w a b) := by
  have hz (i u : Nat) (h : ¬(i ≤ j ∧ u ≤ w)) : at7 p top j w i u = 0 := by
    have hn : ¬(p.ok (offset7 i) (offset7 j) ∧ p.ok (offset7 u) (offset7 w)) := by
      unfold Params.ok offset7
      rw [hd]; omega
    cases top <;> simp only [at7, Params.kernel, Params.mass, ite_eq_right hn,
      Rat.zero_mul, Bool.false_eq_true, ↓reduceIte, R_nil]
  calc
    _ = R 15 (fun i => if i ≤ j then
          R 15 (fun u => if u ≤ w then at7 p top j w i u else 0) else 0) := by
      apply R_ext; intro i _
      split
      next hi =>
        apply R_ext; intro u _
        split
        · rfl
        · exact hz _ _ (by omega)
      next hi =>
        rw [← R_nil 15]
        exact R_ext _ fun u _ => hz _ _ (by omega)
    _ = _ := by
      rw [flip7 j hj]
      apply R_ext; intro a _
      by_cases ha : a ≤ j
      · simp only [grouped7, ha, true_and, ↓reduceIte]
        exact flip7 w hw _
      · simp only [grouped7, ha, false_and, ↓reduceIte, R_nil]

theorem box_groups7 {p : Params} (hd : p.d = 0) (top : Bool) :
    p.partialSum top 7 = R 29 (fun m => R 29 (fun l =>
      pair7 m (fun j w => pair7 l (fun a b => grouped7 p top j w a b)))) := by
  have hx : p.partialSum top 7 =
      R 15 (fun j => R 15 fun w => R 15 fun a => R 15 fun b => grouped7 p top j w a b) := by
    simp only [Params.partialSum, box, signed_align7, unsigned_align7]
    rw [R_swap]
    apply R_ext; intro j hj
    calc
      _ = R 15 (fun i => R 15 fun w => R 15 fun u => at7 p top j w i u) :=
        R_ext _ fun i _ => R_swap _ _ _
      _ = _ := by rw [R_swap]; exact R_ext _ fun w hw => replace7 hd top (by omega) (by omega)
  rw [hx, conv7]
  apply R_ext; intro m _
  rw [← swapConv7]
  unfold pair7
  apply R_ext; intro j _
  split
  · exact conv7 _
  · rfl

open Dicyclic.Bounds
private theorem flag_scale7 {a g t e : Nat}
    (h : a * 2^e * Bounds.odd g = t * 2^(tri g)) :
    (a : Rat) = (t : Rat) * (q e * recip g) := by
  have hh := congrArg (fun n : Nat => (n : Rat)) h
  simp only [Rat.natCast_mul] at hh
  rw [Rat.mul_assoc] at hh
  have hf : ((2^e : Nat) : Rat) * (Bounds.odd g : Rat) *
      (q e * (q (tri g) * recip g)) = 1 := by
    have := odd_clear g
    have := q_clear e
    grind
  have he := clear_factor hh hf
  have hq := q_clear (tri g)
  grind

private theorem term_scale7 {a h k t u e : Nat}
    (hh : a * 2^e * Bounds.odd h * Bounds.odd k = t * u * 2^(tri h) * 2^(tri k)) :
    (a : Rat) = (t : Rat) * ((u : Rat) * q e * (recip h * recip k)) := by
  have he := congrArg (fun n : Nat => (n : Rat)) hh
  simp only [Rat.natCast_mul] at he
  rw [Rat.mul_assoc, Rat.mul_assoc] at he
  have hf : ((2^e : Nat) : Rat) * ((Bounds.odd h : Rat) * (Bounds.odd k : Rat)) *
      (q e * ((q (tri h) * recip h) * (q (tri k) * recip k))) = 1 := by
    have := odd_clear h
    have := odd_clear k
    have := q_clear e
    grind
  have hv := clear_factor he hf
  have := q_clear (tri h)
  have := q_clear (tri k)
  grind

private theorem mean_clear7 (k r c : Nat) :
    ((2^(r*c)+(2^k-1)*Bounds.hit r c : Nat) : Rat) * q (k+r*c) = factor k r c := by
  rw [Rat.natCast_add, Rat.natCast_mul, cast_minus (show 1 ≤ 2^k from Nat.two_pow_pos _),
    Rat.natCast_ofNat, q_add, factor, ← hit_clear]
  have := q_clear k
  have := q_clear (r*c)
  grind


def cell7 (s e p l t : Nat) (top : Bool) : Rat :=
  let h := t + (p-(14+s+e))
  let k := t + (14+s+e-p)
  let c := h+e
  let r := k+l
  q (h*k) * (recip h * recip k) * (if top then factor k r c else 1)

theorem cell_clear7 {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hp : p ≤ 28)
    (hl : l ≤ p) (ht : t ≤ 7) (top : Bool) :
    (Bounds.summand s e p l t top : Rat) = (Bounds.K : Rat) * cell7 s e p l t top := by
  let h := t + (p-(14+s+e))
  let k := t + (14+s+e-p)
  let c := h+e
  let r := k+l
  let num := if top then 2^(r*c)+(2^k-1)*Bounds.hit r c else 2^k*2^(r*c)
  have hh : Bounds.summand s e p l t top * 2^(h*k+k+r*c) * Bounds.odd h * Bounds.odd k =
      Bounds.K * num * 2^(tri h) * 2^(tri k) := Bounds.summand_exact hs he hp hl ht top
  rw [term_scale7 hh, Nat.add_assoc, q_add]
  change _ = (Bounds.K : Rat) * (q (h*k) * (recip h * recip k) * (if top then factor k r c else 1))
  unfold num
  cases top
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.natCast_mul]
    rw [q_add k]
    have := q_clear k
    have := q_clear (r*c)
    grind
  · simp only [↓reduceIte]
    rw [← mean_clear7]
    grind

def flag7 (s e j a : Nat) : Rat :=
  gauss (1-(s : Int)) (offset7 (j-a)) * gauss (1-(s : Int)-e) (offset7 j) * recip a

theorem flag_clear7 {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hj : j ≤ 14) (ha : a ≤ j) :
    (Bounds.weight s e j a : Rat) = (Bounds.W : Rat) * flag7 s e j a := by
  let x := offset7 (j-a)
  let y := offset7 j
  have h0 := (Bounds.exponent_correct hs he hj ha).1
  have h1 : (Bounds.exponent s e j a : Int) = x*(x+(1-s)) + y*(y+(1-s-e)) := by
    rw [h0, Bounds.signed]
    have hx : x = y - a := by unfold x y offset7; omega
    rw [hx]
    unfold y offset7
    grind
  have hp (z a : Int) (hl : -1 ≤ a) (hr : a ≤ 1) : 0 ≤ z*(z+a) := by
    by_cases hz : z = 0
    · subst z; simp
    by_cases h : 0 < z
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hu := hp x (1-s) (by omega) (by omega)
  have hv := hp y (1-s-e) (by omega) (by omega)
  have hx : Bounds.exponent s e j a =
      (x*(x+(1-s))).toNat + (y*(y+(1-s-e))).toNat := by omega
  rw [flag_scale7 (Bounds.weight_exact hs he hj ha), hx, q_add]
  rfl


open Dicyclic.Bounds

theorem center7 {s e j w a b : Nat} (hs : s ≤ 1) (he : e ≤ 1) (ha : a ≤ j) (hb : b ≤ w)
    (top : Bool) : at7 (params7 s e hs he) top j w (j-a) (w-b) =
      flag7 s e j a * flag7 s e w b * R 8 (fun t => cell7 s e (j+w) (a+b) t top) := by
  let p := params7 s e hs he
  unfold at7
  rw [← R_left]
  apply R_ext; intro t _
  have hi : p.ok (offset7 (j-a)) (offset7 j) ∧ p.ok (offset7 (w-b)) (offset7 w) := by
    unfold Params.ok offset7 p params7; dsimp; omega
  let h := t + (j+w-(14+s+e))
  let k := t + (14+s+e-(j+w))
  have hh : p.h (offset7 j) (offset7 w) t = h := by
    unfold Params.h offset7 p h params7; dsimp; omega
  have hk : p.k (offset7 j) (offset7 w) t = k := by
    unfold Params.k offset7 p k params7; dsimp; omega
  have hg {m n : Nat} (hn : n ≤ m) : p.gap (offset7 (m-n)) (offset7 m) = n := by
    unfold Params.gap offset7 p params7; dsimp; omega
  have hr : p.rows (offset7 (j-a)) (offset7 j) (offset7 (w-b)) (offset7 w) t =
      k + (a+b) := by
    unfold Params.rows
    rw [hg ha,hg hb,hk,Nat.add_assoc]
  have hc : p.cols (offset7 j) (offset7 w) t = h+e := by
    unfold Params.cols
    rw [hh]
    rfl
  have hf : p.F (offset7 (j-a)) (offset7 j) (offset7 (w-b)) (offset7 w) t =
      factor k (k+(a+b)) (h+e) := by
    unfold Params.F
    rw [hr,hc,hk]
  change p.kernel _ _ _ _ _ _ = _
  have hA : p.A = 1-(s:Int) := rfl
  have hC : p.C = 1-(s:Int)-e := rfl
  unfold Params.kernel Params.mass Params.bare flag7 cell7
  rw [ite_eq_left hi, hh,hk,hg ha,hg hb,hf,hA,hC]
  dsimp only [h,k]
  cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem grouped_zero7 (r : Params) (top : Bool) {p l : Nat} (hl : p < l) :
    pair7 p (fun j w => pair7 l (fun a b => grouped7 r top j w a b)) = 0 := by
  unfold pair7
  apply Eq.trans _ (R_nil (p+1))
  apply R_ext; intro j hj
  split
  · apply Eq.trans _ (R_nil (l+1))
    apply R_ext; intro a ha
    split
    · simp only [grouped7, ite_eq_right (show ¬(a ≤ j ∧ l-a ≤ p-j) by omega)]
    · rfl
  · rfl

theorem box_triangle7 {p : Params} (hd : p.d = 0) (top : Bool) :
    p.partialSum top 7 = R 29 (fun m => R (m+1) (fun l =>
      pair7 m (fun j w => pair7 l (fun a b => grouped7 p top j w a b)))) := by
  rw [box_groups7 hd top]
  apply R_ext; intro m hm
  rw [R_pad (show m+1 ≤ 29 by omega)]
  apply R_ext; intro l _
  split
  · rfl
  · exact grouped_zero7 p top (by omega)

theorem scaled_mass7 {s e p l : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hp : p ≤ 28)
    (hl : l ≤ p) (top : Bool) :
    ((Bounds.mass s e p l * Bounds.sigma 8 (fun b => Bounds.summand s e p l b top) : Nat) : Rat) =
    (Bounds.scale : Rat) * pair7 p (fun j w =>
      pair7 l (fun a b => grouped7 (params7 s e hs he) top j w a b)) := by
  have hx : (Bounds.sigma 8 (fun b => Bounds.summand s e p l b top) : Rat) =
      (Bounds.K : Rat) * R 8 (fun b => cell7 s e p l b top) := by
    rw [R_cast, ← R_left]
    exact R_ext _ fun b hb => cell_clear7 hs he hp hl (by omega) top
  rw [Rat.natCast_mul, hx, Bounds.mass, R_cast]
  unfold pair7
  rw [← R_right, ← R_left (p+1)]
  apply R_ext; intro j hj
  split
  next hi =>
    rw [R_cast, ← R_right, ← R_left (l+1)]
    apply R_ext; intro a ha
    by_cases h : a ≤ j ∧ l-a ≤ p-j
    · have ht : a ≤ 14 ∧ l-a ≤ 14 := by omega
      have heq := center7 hs he h.1 h.2 top
      rw [show j+(p-j) = p by omega, show a+(l-a) = l by omega] at heq
      simp only [ite_eq_left ht, grouped7, ite_eq_left h, heq, Rat.natCast_mul,
        flag_clear7 hs he hi.1 h.1,flag_clear7 hs he hi.2 h.2,
        Bounds.scale]
      grind
    · simp only [grouped7, ite_eq_right h, Rat.natCast_ofNat, Rat.zero_mul, ite_self, Rat.mul_zero]
  next => rw [Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]

theorem trunc_clear7 {s e : Nat} (hs : s ≤ 1) (he : e ≤ 1) (top : Bool) :
    (Bounds.truncated s e top : Rat) =
      (Bounds.scale : Rat) * (params7 s e hs he).partialSum top 7 := by
  rw [Bounds.truncated, R_cast, box_triangle7 (by rfl) top, ← R_left]
  apply R_ext; intro p hp
  rw [Bounds.subtotal, R_cast, ← R_left]
  exact R_ext _ fun l hl => scaled_mass7 hs he (by omega) (by omega) top


open Dicyclic.Bounds

theorem scaled_tail7 : (Bounds.tail : Rat) = (Bounds.scale : Rat) * Tails.tail 7 := by
  have hh := congrArg (fun z : Nat => (z : Rat)) Bounds.tail_exact.1
  simp only [Rat.natCast_mul] at hh
  have he := clear_factor hh (q_clear 64)
  rw [he]
  have h : ((512 : Nat) : Rat) * ((432*2^8+81 : Nat) : Rat) * q 64 = Tails.tail 7 :=
    by decide +kernel
  rw [← h]
  grind

def certifies7 (p : Params) (b : Nat) :=
  p.meanCut ((b : Rat) / 1000000000000) ∧
  ∃ x : Rat, (∀ y, p.meanCut y → y < x) ∧ x < ((b : Rat)+1)/1000000000000

private theorem clear7 {a b c t x : Rat} (hb : 0 < b) (ht : 0 < t) (hx : 0 ≤ x)
    (hl : c * (x*b + x*t) < x*a * 1000000000000)
    (hu : (x*a + x*t) * 1000000000000 < (c+1) * (x*b)) :
    c/1000000000000 < a/(b+t) ∧ (a+t)/b < (c+1)/1000000000000 := by
  have hd : (0:Rat) < 1000000000000 := by decide +kernel
  have hp : 0 < b+t := by grind
  constructor
  · apply (Rat.lt_div_iff hp).mpr
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hd)
    have hv := Rat.div_mul_cancel (a := c) (Rat.ne_of_gt hd)
    apply Rat.lt_of_mul_lt_mul_left _ hx
    grind
  · apply (Rat.lt_div_iff hd).mpr
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
    have hv := Rat.div_mul_cancel (a := a+t) (Rat.ne_of_gt hb)
    apply Rat.lt_of_mul_lt_mul_left _ hx
    grind

theorem interval7 {s e b : Nat} (hs : s ≤ 1) (he : e ≤ 1) (h : Bounds.bracket s e b) :
    certifies7 (params7 s e hs he) b := by
  let p := params7 s e hs he
  have hl := Rat.natCast_lt_natCast.mpr h.1
  have hu := Rat.natCast_lt_natCast.mpr h.2
  simp only [Rat.natCast_mul, Rat.natCast_add, show (10:Nat)^12 = 1000000000000 by decide,
    Rat.natCast_ofNat, trunc_clear7 hs he, scaled_tail7] at hl hu
  have hg := clear7 (p.denom_pos 7) (tail_pos 7) Rat.natCast_nonneg hl hu
  exact ⟨p.lower_mem (L := 7) hg.1, p.upper 7, fun y hy => p.upper_bound hy 7, hg.2⟩

/-- Strict 12-digit intervals for the four infinite ratios in §6.1. -/
theorem all_four :
    certifies7 (params7 0 0 (by decide) (by decide)) 641282638668 ∧
    certifies7 (params7 1 0 (by decide) (by decide)) 640855225347 ∧
    certifies7 (params7 0 1 (by decide) (by decide)) 644055151948 ∧
    certifies7 (params7 1 1 (by decide) (by decide)) 644055151948 :=
  ⟨interval7 _ _ Bounds.even_zero, interval7 _ _ Bounds.odd_zero,
   interval7 _ _ Bounds.even_nonzero, interval7 _ _ Bounds.odd_nonzero⟩

end Dicyclic.Tails

end
