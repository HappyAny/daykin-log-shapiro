import Scalar
import Certificate

noncomputable section
namespace LogShapiro
set_option maxHeartbeats 10000000

def ratio (a b c : ℝ) := 2*a/(b+c)
def edge (a b : ℝ) := (a-b)/(a+b)
def potential (u : ℝ) := -u/2 - 5*u^2/8 + 3*u^3/16
def flux (a b : ℝ) := potential (edge a b) - 3*Real.log (a+b)/2
def denom (a b c : ℝ) := 24*(a+b)^3*(b+c)^3*(a+b+c)*(2*a+3*b+c)

lemma identity {a b c : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c)
    (hab : 0 < a+b) (hbc : 0 < b+c) :
    minor (ratio a b c) - 3*upper ((a+b)/(b+c))/2
      - potential (edge b c) + potential (edge a b)
      - ((edge a b)^2 + (edge b c)^2)/6 = numerator a b c / denom a b c := by
  have hl : 0 < 2*a+3*b+c := by linarith only [hab,hbc]
  have hm : 0 < a+b+c := by linarith only [ha,hbc]
  unfold minor ratio upper potential edge denom
  rw [show 2*a/(b+c)+2 = 2*(a+b+c)/(b+c) by field_simp; ring,
      show 2*((a+b)/(b+c))+1 = (2*a+3*b+c)/(b+c) by field_simp; ring]
  generalize el : 2*a+3*b+c = l at hl ⊢
  generalize em : a+b+c = m at hm ⊢
  field_simp
  rw [← el, ← em]
  unfold numerator
  ring

theorem local_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a+b) (hbc : 0 < b+c) :
    flux b c - flux a b + ((edge a b)^2 + (edge b c)^2)/6 ≤ minor (ratio a b c) := by
  have hl : 0 < 2*a+3*b+c := by linarith only [hab,hbc]
  have hm : 0 < a+b+c := by linarith only [ha,hbc]
  have hd : 0 < denom a b c := by unfold denom; positivity
  have g := div_nonneg (numerator_nonneg ha hb hc) hd.le
  rw [← identity ha hb hc hab hbc] at g
  have h := log_le_upper (div_pos hab hbc)
  rw [Real.log_div hab.ne' hbc.ne'] at h
  unfold flux
  linarith only [h,g]

#print axioms local_bound
end LogShapiro
