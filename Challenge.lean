module

public import Std

@[expose] public section
section -- Bounds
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
def weight (s e j a : Nat) : Nat := 2^(112 + tri a - exponent s e j a) * (odd 14 / odd a)
def mass (s e p l : Nat) : Nat := sigma (p+1) fun j => if j ≤ 14 ∧ p-j ≤ 14 then sigma (l+1) fun a => if a ≤ j ∧ l-a ≤ p-j then weight s e j a * weight s e (p-j) (l-a) else 0 else 0
def summand (s e p l t : Nat) (top : Bool) : Nat :=
  let h := t + (p - (14+s+e))
  let k := t + (14+s+e-p)
  let r := k+l
  let c := h+e
  let q := 2^(r*c)
  let b := if top then q + (2^k-1)*hit r c else 2^k*q
  (odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))
def subtotal (s e p : Nat) (top : Bool) : Nat := sigma (p+1) fun l => mass s e p l * sigma 8 (fun t => summand s e p l t top)
def truncated (s e : Nat) (top : Bool) := sigma 29 (fun p => subtotal s e p top)
def tail := 512 * (432 * (scale / 2^56) + 81 * (scale / 2^64))
def bracket (s e target : Nat) : Prop := target * (truncated s e false + tail) < truncated s e true * 10^12 ∧ (truncated s e true + tail) * 10^12 < (target+1) * truncated s e false
theorem odd_div {a n : Nat} (h : a ≤ n) : odd n / odd a * odd a = odd n := by sorry
private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n
def signed (s e j a : Nat) : Int :=
  let y := (j:Int)-7
  let x := y-a
  x*(x+1-s) + y*(y+1-e-s)
theorem exponent_correct {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hj : j ≤ 14) (ha : a ≤ j) : (exponent s e j a : Int) = signed s e j a ∧ exponent s e j a ≤ 112 := by sorry
theorem weight_exact {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hj : j ≤ 14) (ha : a ≤ j) : weight s e j a * 2^(exponent s e j a) * odd a = W * 2^(tri a) := by sorry
theorem kernel_exact {h k r c b : Nat} (hh : h ≤ 21) (hk : k ≤ 23) (hr : r ≤ 51) (hc : c ≤ 22) (ht : h ≤ 7 ∨ k ≤ 7) : ((odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))) * 2^(h*k+k+r*c) * odd h * odd k = K * b * 2^(tri h) * 2^(tri k) := by sorry
theorem bounds {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    h ≤ 21 ∧ k ≤ 23 ∧ k+l ≤ 51 ∧ h+e ≤ 22 ∧ (h ≤ 7 ∨ k ≤ 7) := by sorry
theorem tail_exact : tail * 2^64 = 512 * (432 * 2^8 + 81) * scale ∧ 0 < scale := by sorry
theorem summand_exact {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) (top : Bool) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    let r := k+l
    let c := h+e
    let q := 2^(r*c)
    let b := if top then q + (2^k-1)*hit r c else 2^k*q
    summand s e p l t top * 2^(h*k+k+r*c) * odd h * odd k =
      K * b * 2^(tri h) * 2^(tri k) := by sorry
def window (target a b : Nat) := target * b < a * 10^12 ∧ a * 10^12 < (target+1) * b
theorem enclosure {s e target : Nat} (valid : bracket s e target) (a b d : Nat) (hd : 0 < d) (ha : a ≤ tail*d) (hb : b ≤ tail*d) : window target (truncated s e true*d + a) (truncated s e false*d + b) := by sorry
theorem separated {x y a b c d : Nat} (h : window x a b) (g : window y c d) (hxy : y < x) : c*b < a*d := by sorry
theorem even_zero : bracket 0 0 641282638668 := by sorry
theorem odd_zero : bracket 1 0 640855225347 := by sorry
theorem even_nonzero : bracket 0 1 644055151948 := by sorry
theorem odd_nonzero : bracket 1 1 644055151948 := by sorry
theorem parity_gap (a b c d m n : Nat) (hm : 0 < m) (hn : 0 < n) (ha : a ≤ tail*m) (hb : b ≤ tail*m) (hc : c ≤ tail*n) (hd : d ≤ tail*n) : (truncated 1 0 true*n + c) * (truncated 0 0 false*m + b) < (truncated 0 0 true*m + a) * (truncated 1 0 false*n + d) := by sorry
end Dicyclic.Bounds
end
section -- MixedBase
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
def block (s d p v : Nat) : Nat := sigma (p+1) fun i => if i ≤ 12 ∧ p-i ≤ 12 then sigma (v+1) fun j => if j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) then wt s d i j * wt s d (p-i) (v-j) else 0 else 0
def term (s d p v t : Nat) (top : Bool) : Nat :=
  let h := t + (v - (12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  let a := (odd 19 / odd h) * (odd 19 / odd k)
  if top then
    a * (2^(r*c)+(2^k-1)*hit r c) * 2^(power d+tri h+tri k-(h*k+k+r*c))
  else a * 2^(power d+tri h+tri k-h*k)
def series (s d : Nat) (top : Bool) := sigma 25 fun p => sigma 25 fun v => block s d p v * sigma 7 (fun t => term s d p v t top)
def errorD (d : Nat) := 512 * (432 * (scaleD d / 2^42) + 81 * (scaleD d / 2^49))
def gap (d : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  10^6 * (c*b) + 17 * (b*f) < 10^6 * (a*f)
end Dicyclic.Mixed
end
section -- MixedScale
namespace Dicyclic.Mixed
open Dicyclic.Bounds
theorem energy_exact {s i : Nat} (hs : s ≤ 1) (hi : i ≤ 12) : (energy s i : Int) = ((i:Int)-6)*(i-6+1-s) ∧ energy s i ≤ 42 := by sorry
theorem wt_exact {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) : wt s d i j * 2^(energy s i + energy s j) * odd (d+j-i) = amplitude d * 2^(tri (d+j-i)) := by sorry
theorem clear (d h k a b : Nat) (hh : h ≤ 19) (hk : k ≤ 19) (ha : a ≤ power d) : ((odd 19 / odd h)*(odd 19 / odd k)*b*2^(power d+tri h+tri k-a)) * 2^a * odd h * odd k = common d * b * 2^(tri h) * 2^(tri k) := by sorry
theorem dimensions {s d i j u v t : Nat} (hs : s ≤ 1) (hj : j ≤ 12)
    (hv : v ≤ 12) (ht : t ≤ 6) (hi : i ≤ d+j) (hu : u ≤ d+v) :
    let h := t + (j+v-(12+s))
    let k := t + (12+s-(j+v))
    h ≤ 19 ∧ k ≤ 19 ∧ (h+2*d+12+s-(i+u)) = k+(d+j-i)+(d+v-u) := by sorry
theorem evaluated {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24) (ht : t ≤ 6) :
    let h := t + (v-(12+s))
    let k := t + (12+s-v)
    let c := h+2*d
    let r := c+12+s-p
    term s d p v t true * 2^(h*k+k+r*c) * odd h * odd k =
      common d * (2^(r*c)+(2^k-1)*hit r c) * 2^(tri h) * 2^(tri k) ∧
    term s d p v t false * 2^(h*k) * odd h * odd k =
      common d * 2^(tri h) * 2^(tri k) := by sorry
theorem tail_scaled (d : Nat) : errorD d * 2^49 = 512 * (432 * 2^7 + 81) * scaleD d := by sorry
end Dicyclic.Mixed
end
section -- Tails
namespace Dicyclic.Tails
set_option maxHeartbeats 600000
def q (n : Nat) : Rat := (1/2 : Rat)^n
theorem q_zero : q 0 = 1 := by sorry
theorem q_step (n : Nat) : q (n+1) = q n * (1/2) := by sorry
theorem q_pos (n : Nat) : 0 < q n := by sorry
theorem q_nn (n : Nat) : 0 ≤ q n := by sorry
theorem q_mono {n m : Nat} (h : n ≤ m) : q m ≤ q n := by sorry
theorem q_one (n : Nat) : q n ≤ 1 := by sorry
def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))
theorem P_unit (n : Nat) : 0 ≤ P n ∧ P n ≤ 1 := by sorry
theorem P_relative {a b : Nat} (h : a ≤ b) : P a * (1 - q a + q b) ≤ P b ∧ P b ≤ P a := by sorry
theorem P_floor (b : Nat) : 1/4 ≤ P b := by sorry
theorem P_pos (a : Nat) : 0 < P a := by sorry
def recip (a : Nat) := (P a)⁻¹
theorem recip_pos (a : Nat) : 0 < recip a := by sorry
theorem recip_nn (a : Nat) : 0 ≤ recip a := by sorry
theorem recip_bound (a : Nat) : recip a ≤ 4 := by sorry
theorem recip_pair {a b : Nat} (h : a ≤ b) : recip a ≤ recip b ∧ (1 - q a) * recip b ≤ recip a := by sorry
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
theorem gauss_tail {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) : Z a n + U n ≤ Z a L + U L := by sorry
theorem square_tail {L n : Nat} (h : L ≤ n) : Y n + V n ≤ Y L + V L := by sorry
theorem gauss_total {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) : Z a n ≤ 3 := by sorry
theorem square_total (n : Nat) : Y n ≤ 2 := by sorry
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c
def factor (k r c : Nat) := q k + (1 - q k) * probability r c
theorem probability_unit (r c : Nat) : 0 ≤ probability r c ∧ probability r c ≤ 1 := by sorry
theorem factor_unit (k r c : Nat) : 0 ≤ factor k r c ∧ factor k r c ≤ 1 := by sorry
theorem first_column (r c : Nat) : probability (r+1) (c+1) ≤ probability r c + q r ∧ probability r c ≤ probability (r+1) (c+1) + q r := by sorry
theorem diagonal (r c t : Nat) : probability (r+t) (c+t) + 2*q (r+t) ≤ probability r c + 2*q r ∧ probability r c + 2*q (r+t) ≤ probability (r+t) (c+t) + 2*q r := by sorry
def eps := q 50
def slack := 1 - q 20
theorem factor_shift (k r c t : Nat) (hr : 52 ≤ r) : factor k (r+t) (c+t) ≤ factor k r c + eps ∧ factor k r c ≤ factor k (r+t) (c+t) + eps := by sorry
theorem slack_pair {a b : Nat} (ha : 20 ≤ a) (h : a ≤ b) : recip a ≤ recip b ∧ slack * recip b ≤ recip a := by sorry
variable {α : Type}
theorem sum_nonneg (xs : List α) {f : α → Rat} (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ sum xs f := by sorry
theorem sum_mono (xs : List α) {f g : α → Rat} (h : ∀ i ∈ xs, f i ≤ g i) : sum xs f ≤ sum xs g := by sorry
theorem sum_left (xs : List α) (a : Rat) (f : α → Rat) : sum xs (fun x => a * f x) = a * sum xs f := by sorry
theorem sum_right (xs : List α) (a : Rat) (f : α → Rat) : sum xs (fun x => f x * a) = sum xs f * a := by sorry
theorem sum_sub (xs : List α) (f g : α → Rat) : sum xs (fun x => f x - g x) = sum xs f - sum xs g := by sorry
theorem signed_mono {L n : Nat} (h : L ≤ n) {f : Int → Rat} (hp : ∀ i, 0 ≤ f i) : sum (signed L) f ≤ sum (signed n) f := by sorry
theorem unsigned_mono {L n : Nat} (h : L ≤ n) {f : Nat → Rat} (hp : ∀ i, 0 ≤ f i) : sum (unsigned L) f ≤ sum (unsigned n) f := by sorry
abbrev Kernel := Int → Int → Int → Int → Nat → Rat
def box (n : Nat) (f : Kernel) := sum (signed n) fun i => sum (signed n) fun j => sum (signed n) fun u => sum (signed n) fun v => sum (unsigned n) fun b => f i j u v b
theorem box_sub (n : Nat) (f g : Kernel) : box n (fun i j u v b => f i j u v b - g i j u v b) = box n f - box n g := by sorry
theorem box_left (n : Nat) (a : Rat) (f : Kernel) : box n (fun i j u v b => a * f i j u v b) = a * box n f := by sorry
theorem box_cmp (n : Nat) {f g : Kernel} (h : ∀ i ∈ signed n, ∀ j ∈ signed n, ∀ u ∈ signed n, ∀ v ∈ signed n, ∀ b ∈ unsigned n, f i j u v b ≤ g i j u v b) : box n f ≤ box n g := by sorry
theorem box_mono {f : Kernel} {L n : Nat} (h : L ≤ n) (hp : ∀ i j u v b, 0 ≤ f i j u v b) : box L f ≤ box n f := by sorry
def major (a c : Int) : Kernel := fun i j u v b => 256 * (gauss a i * (gauss c j * (gauss a u * (gauss c v * square b))))
theorem major_exact (a c : Int) (n : Nat) : box n (major a c) = 256 * (Z a n * (Z c n * (Z a n * (Z c n * Y n)))) := by sorry
theorem prod_le {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a*c ≤ b*d := by sorry
def tail (L : Nat) := 512 * (432*q (L*(L+1)) + 81*q ((L+1)*(L+1)))
theorem major_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) : box n (major a c) - box L (major a c) ≤ tail L := by sorry
theorem dominated_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) {f : Kernel} (hf : ∀ i j u v b, f i j u v b ≤ major a c i j u v b) : box n f ≤ box L f + tail L := by sorry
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
def F (i j u v : Int) (b : Nat) := factor (p.k j v b) (p.rows i j u v b) (p.cols j v b)
def bare (i j u v : Int) (b : Nat) := gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v * (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))
def mass (i j u v : Int) (b : Nat) := if p.ok i j ∧ p.ok u v then p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v)) else 0
def kernel (top : Bool) : Kernel := fun i j u v b => if top then p.mass i j u v b * p.F i j u v b else p.mass i j u v b
def partialSum (top : Bool) (n : Nat) := box n (p.kernel top)
theorem bare_nn (i j u v : Int) (b : Nat) : 0 ≤ p.bare i j u v b := by sorry
theorem mass_nn (i j u v : Int) (b : Nat) : 0 ≤ p.mass i j u v b := by sorry
theorem kernel_unit (top : Bool) (i j u v : Int) (b : Nat) : 0 ≤ p.kernel top i j u v b ∧ p.kernel top i j u v b ≤ p.mass i j u v b := by sorry
theorem mass_dom (i j u v : Int) (b : Nat) : p.mass i j u v b ≤ major p.A p.C i j u v b := by sorry
theorem partial_mono {L n : Nat} (h : L ≤ n) (top : Bool) : p.partialSum top L ≤ p.partialSum top n := by sorry
theorem partial_tail {L n : Nat} (h : L ≤ n) (top : Bool) : p.partialSum top n ≤ p.partialSum top L + tail L := by sorry
end Params
theorem tail_pos (L : Nat) : 0 < tail L := by sorry
theorem tail_decay (n : Nat) : tail n * ((n : Rat)+1) ≤ 262656 := by sorry
theorem tail_small (x : Rat) (hx : 0 < x) : ∃ L : Nat, ∀ n, L ≤ n → tail n < x := by sorry
namespace Params
variable (p : Params)
theorem denom_pos (n : Nat) : 0 < p.partialSum false n := by sorry
theorem unit (n : Nat) : 0 ≤ p.partialSum true n ∧ p.partialSum true n ≤ p.partialSum false n := by sorry
theorem all_boxes (top : Bool) (L n : Nat) : p.partialSum top n ≤ p.partialSum top L + tail L := by sorry
def meanCut (x : Rat) : Prop := ∃ n : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, p.partialSum false j ≤ b) ∧ x * b < p.partialSum true n
def lower (L : Nat) := p.partialSum true L / (p.partialSum false L + tail L)
def upper (L : Nat) := (p.partialSum true L + tail L) / p.partialSum false L
theorem lower_mem {x : Rat} {L : Nat} (hx : x < p.lower L) : p.meanCut x := by sorry
theorem upper_bound {x : Rat} (hx : p.meanCut x) (L : Nat) : x < p.upper L := by sorry
theorem mean_iff (x : Rat) : p.meanCut x ↔ ∃ L, x < p.lower L := by sorry
end Params
def rho := (slack*slack)⁻¹
def loss := rho - 1 + eps
theorem slack_pos : 0 < slack := by sorry
theorem rho_ge : 1 ≤ rho := by sorry
theorem loss_pos : 0 ≤ loss := by sorry
theorem loss_small : 1/100000 + 2*loss < 17/1000000 := by sorry
structure Shift (a b a' b' : Rat) : Prop where
  bd : b ≤ b'
  bu : b' ≤ rho * b
  ad : a - eps * b ≤ a'
  au : a' - eps * b' ≤ rho * a
def centered (s d : Nat) (hs : s ≤ 1) : Params := ⟨s,0,d,hs,Nat.zero_le _⟩
theorem finite_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.partialSum true 6) (p.partialSum false 6)
      (r.partialSum true 6) (r.partialSum false 6) := by sorry
theorem enclosure_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    p.lower 6 ≤ r.lower 6 + loss ∧ r.upper 6 ≤ p.upper 6 + loss := by sorry
def even (d : Nat) := centered 0 d (by decide)
def odd (d : Nat) := centered 1 d (by decide)
theorem transfer (d : Nat) (finite : (odd (min d 32)).upper 6 + 17/1000000 < (even (min d 32)).lower 6) : ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) := by sorry
open Dicyclic.Bounds
theorem q_add (a b : Nat) : q (a+b) = q a * q b := by sorry
theorem q_clear (n : Nat) : ((2^n : Nat) : Rat) * q n = 1 := by sorry
theorem cast_minus {n a : Nat} (h : a ≤ n) : ((n-a : Nat) : Rat) = (n : Rat) - a := by sorry
theorem P_clear (a : Nat) : (Bounds.odd a : Rat) * q (tri a) = P a := by sorry
theorem odd_clear (a : Nat) : (Bounds.odd a : Rat) * (q (tri a) * recip a) = 1 := by sorry
theorem hit_clear (r c : Nat) : (Bounds.hit r c : Rat) * q (r*c) = probability r c := by sorry
open Dicyclic.Bounds Dicyclic.Mixed
theorem clear_factor {a b c : Rat} (he : a * b = c) {x : Rat} (hx : b * x = 1) : a = c * x := by sorry
def cell (s d p v t : Nat) (top : Bool) : Rat :=
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  q (h*k) * (recip h * recip k) * (if top then factor k r c else 1)
theorem cell_clear {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24) (ht : t ≤ 6) (top : Bool) : (Mixed.term s d p v t top : Rat) = (Mixed.common d : Rat) * cell s d p v t top := by sorry
def offset (i : Nat) := (i : Int) - 6
def flag (s d i j : Nat) : Rat := gauss (1-(s : Int)) (offset i) * gauss (1-(s : Int)) (offset j) * recip (d+j-i)
theorem flag_clear {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) : (Mixed.wt s d i j : Rat) = (Mixed.amplitude d : Rat) * flag s d i j := by sorry
open Dicyclic.Bounds
def R (n : Nat) (f : Nat → Rat) := sum (List.range n) f
theorem R_zero (f : Nat → Rat) : R 0 f = 0 := by sorry
theorem R_step (n : Nat) (f : Nat → Rat) : R (n+1) f = R n f + f n := by sorry
theorem R_cast (n : Nat) (f : Nat → Nat) : (Bounds.sigma n f : Rat) = R n (fun i => (f i : Rat)) := by sorry
theorem R_ext (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) : R n f = R n g := by sorry
theorem R_add (n : Nat) (f g : Nat → Rat) : R n (fun i => f i + g i) = R n f + R n g := by sorry
theorem R_left (n : Nat) (a : Rat) (f : Nat → Rat) : R n (fun i => a * f i) = a * R n f := by sorry
theorem R_right (n : Nat) (a : Rat) (f : Nat → Rat) : R n (fun i => f i * a) = R n f * a := by sorry
theorem R_nil (n : Nat) : R n (fun _ => 0) = 0 := by sorry
theorem R_swap (n m : Nat) (f : Nat → Nat → Rat) : R n (fun i => R m (fun j => f i j)) = R m (fun j => R n (fun i => f i j)) := by sorry
theorem R_pad {n m : Nat} (h : n ≤ m) (f : Nat → Rat) : R n f = R m (fun i => if i < n then f i else 0) := by sorry
theorem R_delta {n k : Nat} (h : k < n) (f : Nat → Rat) : R n (fun j => if j = k then f j else 0) = f k := by sorry
theorem convolution (f : Nat → Nat → Rat) : R 13 (fun i => R 13 (fun j => f i j)) = R 25 (fun p => R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)) := by sorry
theorem signed_align (f : Int → Rat) : sum (signed 6) f = R 13 (fun i => f (offset i)) := by sorry
theorem unsigned_align (f : Nat → Rat) : sum (unsigned 6) f = R 7 f := by sorry
def pair (p : Nat) (f : Nat → Nat → Rat) := R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)
theorem box_groups (f : Kernel) : box 6 f = R 25 (fun p => R 25 (fun v => pair p (fun i u => pair v (fun j w => R 7 fun b => f (offset i) (offset j) (offset u) (offset w) b)))) := by sorry
open Dicyclic.Mixed
def admissible (d i j u w : Nat) := i ≤ d+j ∧ u ≤ d+w
instance (d i j u w : Nat) : Decidable (admissible d i j u w) := by
  unfold admissible; infer_instance
def unitCell (s d p v i j u w : Nat) (top : Bool) := if admissible d i j u w then flag s d i j * flag s d u w * R 7 (fun b => cell s d p v b top) else 0
theorem center_group {s p v i j u w d : Nat} (hs : s ≤ 1) (hp : i+u = p) (hv : j+w = v) (top : Bool) : (R 7 fun b => (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b) = unitCell s d p v i j u w top := by sorry
open Dicyclic.Mixed Dicyclic.Bounds
theorem cast_cell_sum {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) : (Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Rat) = (Mixed.common d : Rat) * R 7 (fun b => cell s d p v b top) := by sorry
theorem series_clear {s : Nat} (hs : s ≤ 1) (d : Nat) (top : Bool) : (Mixed.series s d top : Rat) = (scaleD d : Rat) * (centered s d hs).partialSum top 6 := by sorry
theorem error_clear (d : Nat) : (Mixed.errorD d : Rat) = (scaleD d : Rat) * Tails.tail 6 := by sorry
open Dicyclic.Mixed
theorem finite_gap {d : Nat} (h : Mixed.gap d) : (odd d).upper 6 + 17/1000000 < (even d).lower 6 := by sorry
theorem all_even (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (d : Nat) : ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) := by sorry
end Dicyclic.Tails
end
section -- MatrixHit
namespace Dicyclic.MatrixHit
set_option maxHeartbeats 600000
open Classical
@[reducible] def V : Nat → Type
  | 0 => Unit
  | n+1 => Bool × V n
def zero : (n : Nat) → V n
  | 0 => ()
  | n+1 => (false, zero n)
def add : (n : Nat) → V n → V n → V n
  | 0, _, _ => ()
  | n+1, u, v => (u.1 ^^ v.1, add n u.2 v.2)
theorem add_zero (n : Nat) (v : V n) : add n v (zero n) = v := by sorry
theorem add_self (n : Nat) (v : V n) : add n v v = zero n := by sorry
theorem add_comm (n : Nat) (u v : V n) : add n u v = add n v u := by sorry
theorem add_assoc (n : Nat) (u v w : V n) : add n (add n u v) w = add n u (add n v w) := by sorry
theorem add_twice (n : Nat) (u v : V n) : add n (add n u v) v = u := by sorry
theorem eq_iff (n : Nat) (u v : V n) : add n u v = zero n ↔ u = v := by sorry
def vectors : (n : Nat) → (V n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => vectors n (fun v => f (false,v)) + vectors n (fun v => f (true,v))
theorem vectors_const (n c : Nat) : vectors n (fun _ => c) = 2^n * c := by sorry
theorem vectors_add (n : Nat) (f g : V n → Nat) : vectors n (fun v => f v + g v) = vectors n f + vectors n g := by sorry
theorem vectors_scale (n a : Nat) (f : V n → Nat) : vectors n (fun v => a * f v) = a * vectors n f := by sorry
theorem vectors_translation (n : Nat) (u : V n) (f : V n → Nat) : vectors n (fun v => f (add n v u)) = vectors n f := by sorry
theorem vectors_single (n : Nat) (u : V n) (a : Nat) : vectors n (fun v => if v = u then a else 0) = a := by sorry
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
theorem projection (n : Nat) (x : V (n+1)) (hx : x ≠ zero (n+1)) : Nonempty (Projection n x) := by sorry
theorem project_eq {n : Nat} {x : V (n+1)} (p : Projection n x) (u v : V (n+1)) : p.map u = p.map v ↔ u = v ∨ add (n+1) u x = v := by sorry
@[reducible] def Mat (r : Nat) : Nat → Type
  | 0 => Unit
  | c+1 => V r × Mat r c
def act (r : Nat) : (c : Nat) → Mat r c → V c → V r
  | 0, _, _ => zero r
  | c+1, m, z =>
    if z.1 then add r (act r c m.2 z.2) m.1 else act r c m.2 z.2
def spans (r c : Nat) (m : Mat r c) (y : V r) := ∃ z, act r c m z = y
theorem act_zero (r c : Nat) (m : Mat r c) : act r c m (zero c) = zero r := by sorry
theorem spans_zero (r c : Nat) (m : Mat r c) : spans r c m (zero r) := by sorry
theorem zero_column (r c : Nat) (m : Mat r c) (y : V r) : spans r (c+1) (zero r,m) y ↔ spans r c m y := by sorry
theorem target_column (r c : Nat) (m : Mat r c) (y : V r) : spans r (c+1) (y,m) y := by sorry
def mapCols (r s : Nat) (f : V r → V s) : (c : Nat) → Mat r c → Mat s c
  | 0, _ => ()
  | c+1, m => (f m.1, mapCols r s f c m.2)
theorem act_map {n : Nat} {x : V (n+1)} (p : Projection n x) (c : Nat) (m : Mat (n+1) c) (z : V c) : act n c (mapCols (n+1) n p.map c m) z = p.map (act (n+1) c m z) := by sorry
theorem other_column {n : Nat} {x : V (n+1)} (p : Projection n x) (c : Nat) (m : Mat (n+1) c) (y : V (n+1)) : spans (n+1) (c+1) (x,m) y ↔ spans n c (mapCols (n+1) n p.map c m) (p.map y) := by sorry
def matrices (r : Nat) : (c : Nat) → (Mat r c → Nat) → Nat
  | 0, f => f ()
  | c+1, f => vectors r (fun u => matrices r c (fun m => f (u,m)))
theorem matrices_const (r c a : Nat) : matrices r c (fun _ => a) = 2^(r*c)*a := by sorry
theorem matrices_proj {n : Nat} {x : V (n+1)} (p : Projection n x) (c : Nat) (f : Mat n c → Nat) : matrices (n+1) c (fun m => f (mapCols (n+1) n p.map c m)) = 2^c * matrices n c f := by sorry
noncomputable def single (n : Nat) (x : V n) (a : Nat) (v : V n) := if v = x then a else 0
theorem single_count (n : Nat) (x : V n) (a : Nat) : vectors n (single n x a) = a := by sorry
theorem vectors_two (n : Nat) {x y : V (n+1)} (hne : x ≠ y) (f : V (n+1) → Nat) (a b c : Nat) (ha : f x = a) (hb : f y = b) (hc : ∀ z, z ≠ x → z ≠ y → f z = c) : vectors (n+1) f = a+b+(2^(n+1)-2)*c := by sorry
noncomputable def hits (r c : Nat) (y : V r) := matrices r c (fun m => if spans r c m y then 1 else 0)
theorem hits_zero (r c : Nat) : hits r c (zero r) = 2^(r*c) := by sorry
theorem hits_count (r c : Nat) (y : V r) (hy : y ≠ zero r) : hits r c y = Bounds.hit r c := by sorry
theorem probability_exact (r c : Nat) (y : V r) (hy : y ≠ zero r) : (hits r c y : Rat) / (matrices r c (fun _ => 1) : Rat) = Tails.probability r c := by sorry
def join (l : Nat) : (k : Nat) → V l → V k → V (l+k)
  | 0, w, _ => w
  | k+1, w, u => (u.1, join l k w u.2)
theorem join_zero (l k : Nat) : join l k (zero l) (zero k) = zero (l+k) := by sorry
theorem join_add (l k : Nat) (w w' : V l) (u u' : V k) : add (l+k) (join l k w u) (join l k w' u') = join l k (add l w w') (add k u u') := by sorry
theorem join_inj (l k : Nat) (w w' : V l) (u u' : V k) : join l k w u = join l k w' u' ↔ w = w' ∧ u = u' := by sorry
theorem vectors_join (l k : Nat) (f : V (l+k) → Nat) : vectors (l+k) f = vectors k (fun u => vectors l (fun w => f (join l k w u))) := by sorry
theorem vectors_swap (l k : Nat) (f : V l → V k → Nat) : vectors l (fun u => vectors k (fun v => f u v)) = vectors k (fun v => vectors l (fun u => f u v)) := by sorry
theorem matrices_swap (r c k : Nat) (f : Mat r c → V k → Nat) : matrices r c (fun m => vectors k (fun v => f m v)) = vectors k (fun v => matrices r c (fun m => f m v)) := by sorry
def stack (l k : Nat) : (c : Nat) → Mat l c → Mat k c → Mat (l+k) c
  | 0, _, _ => ()
  | c+1, m, t => (join l k m.1 t.1, stack l k c m.2 t.2)
theorem matrices_stack (l k c : Nat) (f : Mat (l+k) c → Nat) : matrices (l+k) c f = matrices k c (fun t => matrices l c (fun m => f (stack l k c m t))) := by sorry
theorem act_stack (l k c : Nat) (m : Mat l c) (t : Mat k c) (z : V c) : act (l+k) c (stack l k c m t) z = join l k (act l c m z) (act k c t z) := by sorry
theorem stack_iff (l k c : Nat) (m : Mat l c) (t : Mat k c) (y : V k) : spans (l+k) c (stack l k c m t) (join l k (zero l) y) ↔ ∃ z, act l c m z = zero l ∧ act k c t z = y := by sorry
noncomputable def restricted (k l c : Nat) := vectors k (fun y => matrices k c (fun t => matrices l c (fun m => if ∃ z, act l c m z = zero l ∧ act k c t z = y then 1 else 0)))
theorem restricted_count (k l c : Nat) : restricted k l c = 2^((l+k)*c) + (2^k-1) * Bounds.hit (l+k) c := by sorry
theorem sample_size (k l c : Nat) : vectors k (fun _ => matrices k c (fun _ => matrices l c (fun _ => 1))) = 2^k * 2^((l+k)*c) := by sorry
theorem factor_exact (k l c : Nat) : (restricted k l c : Rat) / (vectors k (fun _ => matrices k c (fun _ => matrices l c (fun _ => 1))) : Rat) = Tails.factor k (k+l) c := by sorry
theorem cell_exact (p : Tails.Params) (i j u v : Int) (b : Nat) :
    let k := p.k j v b
    let l := p.gap i j + p.gap u v
    let c := p.cols j v b
    (restricted k l c : Rat) /
        (vectors k (fun _ => matrices k c (fun _ => matrices l c (fun _ => 1))) : Rat) =
      p.F i j u v b := by sorry
end Dicyclic.MatrixHit
end
section -- Series7
namespace Dicyclic.Tails
set_option maxHeartbeats 600000
theorem conv7 (f : Nat → Nat → Rat) : R 15 (fun i => R 15 (fun j => f i j)) = R 29 (fun p => R (p+1) (fun i => if i ≤ 14 ∧ p-i ≤ 14 then f i (p-i) else 0)) := by sorry
def offset7 (n : Nat) := (n : Int) - 7
theorem signed_align7 (f : Int → Rat) : sum (signed 7) f = R 15 (fun i => f (offset7 i)) := by sorry
theorem unsigned_align7 (f : Nat → Rat) : sum (unsigned 7) f = R 8 f := by sorry
def pair7 (p : Nat) (f : Nat → Nat → Rat) := R (p+1) (fun i => if i ≤ 14 ∧ p-i ≤ 14 then f i (p-i) else 0)
theorem swapConv7 (p m : Nat) (f : Nat → Nat → Nat → Rat) : pair7 p (fun i u => R m (fun j => f i u j)) = R m (fun j => pair7 p fun i u => f i u j) := by sorry
def params7 (s e : Nat) (hs : s ≤ 1) (he : e ≤ 1) : Params := ⟨s,e,0,hs,he⟩
def at7 (p : Params) (top : Bool) (j w i u : Nat) := R 8 fun t => p.kernel top (offset7 i) (offset7 j) (offset7 u) (offset7 w) t
def grouped7 (p : Params) (top : Bool) (j w a b : Nat) := if a ≤ j ∧ b ≤ w then at7 p top j w (j-a) (w-b) else 0
theorem box_groups7 {p : Params} (hd : p.d = 0) (top : Bool) : p.partialSum top 7 = R 29 (fun m => R 29 (fun l => pair7 m (fun j w => pair7 l (fun a b => grouped7 p top j w a b)))) := by sorry
open Dicyclic.Bounds
def cell7 (s e p l t : Nat) (top : Bool) : Rat :=
  let h := t + (p-(14+s+e))
  let k := t + (14+s+e-p)
  let c := h+e
  let r := k+l
  q (h*k) * (recip h * recip k) * (if top then factor k r c else 1)
theorem cell_clear7 {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) (top : Bool) : (Bounds.summand s e p l t top : Rat) = (Bounds.K : Rat) * cell7 s e p l t top := by sorry
def flag7 (s e j a : Nat) : Rat := gauss (1-(s : Int)) (offset7 (j-a)) * gauss (1-(s : Int)-e) (offset7 j) * recip a
theorem flag_clear7 {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hj : j ≤ 14) (ha : a ≤ j) : (Bounds.weight s e j a : Rat) = (Bounds.W : Rat) * flag7 s e j a := by sorry
open Dicyclic.Bounds
theorem center7 {s e j w a b : Nat} (hs : s ≤ 1) (he : e ≤ 1) (ha : a ≤ j) (hb : b ≤ w) (top : Bool) : at7 (params7 s e hs he) top j w (j-a) (w-b) = flag7 s e j a * flag7 s e w b * R 8 (fun t => cell7 s e (j+w) (a+b) t top) := by sorry
theorem box_triangle7 {p : Params} (hd : p.d = 0) (top : Bool) : p.partialSum top 7 = R 29 (fun m => R (m+1) (fun l => pair7 m (fun j w => pair7 l (fun a b => grouped7 p top j w a b)))) := by sorry
theorem scaled_mass7 {s e p l : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hp : p ≤ 28) (hl : l ≤ p) (top : Bool) : ((Bounds.mass s e p l * Bounds.sigma 8 (fun b => Bounds.summand s e p l b top) : Nat) : Rat) = (Bounds.scale : Rat) * pair7 p (fun j w => pair7 l (fun a b => grouped7 (params7 s e hs he) top j w a b)) := by sorry
theorem trunc_clear7 {s e : Nat} (hs : s ≤ 1) (he : e ≤ 1) (top : Bool) : (Bounds.truncated s e top : Rat) = (Bounds.scale : Rat) * (params7 s e hs he).partialSum top 7 := by sorry
open Dicyclic.Bounds
theorem scaled_tail7 : (Bounds.tail : Rat) = (Bounds.scale : Rat) * Tails.tail 7 := by sorry
def certifies7 (p : Params) (b : Nat) := p.meanCut ((b : Rat) / 1000000000000) ∧ ∃ x : Rat, (∀ y, p.meanCut y → y < x) ∧ x < ((b : Rat)+1)/1000000000000
theorem interval7 {s e b : Nat} (hs : s ≤ 1) (he : e ≤ 1) (h : Bounds.bracket s e b) : certifies7 (params7 s e hs he) b := by sorry
theorem all_four : certifies7 (params7 0 0 (by decide) (by decide)) 641282638668 ∧ certifies7 (params7 1 0 (by decide) (by decide)) 640855225347 ∧ certifies7 (params7 0 1 (by decide) (by decide)) 644055151948 ∧ certifies7 (params7 1 1 (by decide) (by decide)) 644055151948 := by sorry
end Dicyclic.Tails
end
