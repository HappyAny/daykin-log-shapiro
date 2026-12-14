import LogShapiro
import PowerScalar

noncomputable section
namespace LogShapiro
open Finset
set_option maxHeartbeats 10000000

def powerSum (n : ℕ) (x : ℕ → ℝ) (p : ℝ) := ∑ i ∈ range n, (R x i)^p

variable {n : ℕ} {x : ℕ → ℝ}
namespace Power

def potential (u : ℝ) := -u/2 - 137*u^2/720 + u^3/30
def flux (a b : ℝ) := potential (edge a b) - 3*Real.log (a+b)/2
def denom (a b c : ℝ) := 2520*(a+b)^3*(b+c)^3*(2*a+b+c)*(2*a+3*b+c)

lemma identity {a b c : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c)
    (hab : 0 < a+b) (hbc : 0 < b+c) :
    powerMinor (ratio a b c) - 3*upper ((a+b)/(b+c))/2
      - potential (edge b c) + potential (edge a b)
      - ((edge a b)^2 + (edge b c)^2)/720 = powerNumerator a b c / denom a b c := by
  have hl : 0 < 2*a+3*b+c := by linarith only [hab,hbc]
  have hm : 0 < 2*a+b+c := by linarith only [ha,hbc]
  unfold powerMinor ratio upper potential edge denom
  rw [show 2*a/(b+c)+1 = (2*a+b+c)/(b+c) by field_simp; ring,
      show 2*((a+b)/(b+c))+1 = (2*a+3*b+c)/(b+c) by field_simp; ring]
  generalize el : 2*a+3*b+c = l at hl ⊢
  generalize em : 2*a+b+c = m at hm ⊢
  field_simp
  rw [← el, ← em]
  unfold powerNumerator
  ring

theorem local_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a+b) (hbc : 0 < b+c) :
    flux b c - flux a b + ((edge a b)^2 + (edge b c)^2)/720 ≤ powerMinor (ratio a b c) := by
  have hl : 0 < 2*a+3*b+c := by linarith only [hab,hbc]
  have hm : 0 < 2*a+b+c := by linarith only [ha,hbc]
  have hd : 0 < denom a b c := by unfold denom; positivity
  have g := div_nonneg (powerNumerator_nonneg ha hb hc) hd.le
  rw [← identity ha hb hc hab hbc] at g
  have h := log_le_upper (div_pos hab hbc)
  rw [Real.log_div hab.ne' hbc.ne'] at h
  unfold flux
  linarith only [h,g]

def J (x : ℕ → ℝ) (i : ℕ) := flux (x i) (x (i+1))

theorem minor_sum (h : Cycle n x) :
    energy n x / 360 ≤ ∑ i ∈ range n, powerMinor (R x i) := by
  have hj := shift (n := n) (J x) (shift_edge h flux)
  have he := shift (n := n) (E x) (shift_edge h (fun a b => (edge a b)^2))
  have H : ∑ i ∈ range n, (J x (i+1) - J x i + (E x i + E x (i+1))/720)
      ≤ ∑ i ∈ range n, powerMinor (R x i) :=
    sum_le_sum fun i _ => local_bound (h.nonneg i) (h.nonneg (i+1))
      (h.nonneg (i+2)) (h.adjacent i) (h.adjacent (i+1))
  simp only [sum_add_distrib, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, hj, he] at H
  unfold energy
  linarith only [H]

#print axioms local_bound
#print axioms minor_sum
end Power

/-- A uniform stability bound for every real exponent at least 13/12. -/
theorem power_stability (h : Cycle n x) {p : ℝ} (hp : 13/12 ≤ p) :
    (n : ℝ) + p * energy n x / 360 ≤ powerSum n x p := by
  have h1 := mul_le_mul_of_nonneg_left (Power.minor_sum h) (show 0 ≤ p by linarith only [hp])
  have h2 : ∑ i ∈ range n, p * powerMinor (R x i) ≤ ∑ i ∈ range n, ((R x i)^p - 1) :=
    sum_le_sum (fun i _ => power_bound hp (ratio_nonneg h i))
  rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h2
  unfold powerSum
  linarith only [h1,h2]

theorem power_eq (h : Cycle n x) {p : ℝ} (hp : 13/12 ≤ p) :
    powerSum n x p = (n : ℝ) ↔ ∀ i, x i = x 0 := by
  constructor
  · intro hh
    apply (energy_zero_iff h).mp
    by_contra hne
    have he : 0 < energy n x := lt_of_le_of_ne (energy_nonneg n x) (Ne.symm hne)
    have hp' : 0 < p := by linarith only [hp]
    linarith only [power_stability h hp, hh, mul_pos hp' he]
  · intro he
    simp [powerSum,constant_ratio h he]

#print axioms power_stability
#print axioms power_eq
end LogShapiro
