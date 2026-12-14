import Blocks

noncomputable section
namespace LogShapiro
open Blocks
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

lemma radical_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^17 < y^16) :
    x^(17/16 : ℝ) < y := by
  have e : (x^(17/16 : ℝ))^16 = x^17 := by
    rw [← Real.rpow_mul_natCast hx,
      show (17/16:ℝ) * (↑(16:ℕ) : ℝ) = ↑(17:ℕ) by norm_num, Real.rpow_natCast]
  by_contra! h'
  rw [← e] at h
  exact (not_le_of_gt h) (pow_le_pow_left₀ hy h' 16)

def jump : ℝ := (201/200:ℝ)^62
def step : ℝ := 200/201

lemma example_cost :
    (((2/jump)^(17/16:ℝ) + 62 * unitCost (17/16) step)*1000 +
      overhead (17/16) step) < 6400345/100 := by
  have a : (2/jump)^(17/16:ℝ) < 15036788/10000000 := by
    apply radical_upper (by norm_num [jump]) (by norm_num)
    norm_num [jump]
  have b : unitCost (17/16) step < 10079773/10000000 := by
    apply radical_upper (by norm_num [step]) (by norm_num)
    norm_num [step]
  have c : cost (17/16) 1 0 1 < 20885476/10000000 := by
    apply radical_upper (by norm_num [ratio]) (by norm_num)
    norm_num [ratio]
  have d : cost (17/16) 0 1 step = 0 := by norm_num [cost,ratio,Real.zero_rpow]
  have e : cost (17/16) 1 step 1 < 10026499/10000000 := by
    apply radical_upper (by norm_num [ratio,step]) (by norm_num)
    norm_num [ratio,step]
  have f : cost (17/16) step 1 0 < 20775091/10000000 := by
    apply radical_upper (by norm_num [ratio,step]) (by norm_num)
    norm_num [ratio,step]
  unfold overhead
  linarith only [a,b,c,d,e,f]

theorem finite_example :
    ∃ x : ℕ → ℝ, Cycle 64004 x ∧ powerSum 64004 x (17/16) < 6400345/100 := by
  have hj : 0 < jump := by unfold jump; positivity
  have hs : 0 < step := by norm_num [step]
  have hm : jump * step^62 = 1 := by
    unfold jump
    rw [← mul_pow]
    norm_num [step]
  have h := closed (by norm_num : (0:ℝ) < 17/16) hj hs hm 1000
  have h' : Walk (17/16) spare spare 64004
      ((((2/jump)^(17/16:ℝ) + 62 * unitCost (17/16) step)*1000) + overhead (17/16) step) := by
    simpa only [Nat.cast_ofNat] using h
  obtain ⟨x,hx,he⟩ := h'.periodic (by decide)
  exact ⟨x,hx,by rw [← he]; exact example_cost⟩

#print axioms example_cost
#print axioms finite_example
end LogShapiro
