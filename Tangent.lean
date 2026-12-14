import PowerScalar
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
namespace LogShapiro
open Real Set Filter Topology
set_option maxHeartbeats 3000000

def decay (p w : ℝ) := (2 / (exp (-w) + exp (-w)*exp (-w)))^p

lemma decay_deriv (p : ℝ) : HasDerivAt (decay p) (3*p/2) 0 := by
  have i := (hasDerivAt_id' (0:ℝ)).neg.exp
  have b := i.add (i.mul i)
  have c := (hasDerivAt_const (0:ℝ) (2:ℝ)).div b (by norm_num)
  have d := c.rpow_const (p := p) (Or.inl (by norm_num))
  convert d using 1
  · funext w; rfl
  norm_num
  ring

lemma slope_limit (p : ℝ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun k : ℕ => (k:ℝ) * (decay p (z/k) - 1)) atTop (𝓝 (z*(3*p/2))) := by
  have ht : Tendsto (fun k : ℕ => z/(k:ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    exact (div_pos hz (by exact_mod_cast hk : 0 < (k:ℝ))).ne'
  have ht' := tendsto_const_nhds (x := z) |>.mul ((decay_deriv p).tendsto_slope_zero.comp ht)
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  have h0 : decay p 0 = 1 := by norm_num [decay]
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [Function.comp_apply,smul_eq_mul,zero_add,h0]
  field_simp

def lower : ℝ := (Real.log (3/2)+1/3)/Real.log 2

lemma lower_gt : (17:ℝ)/16 < lower := by
  have ha := log_le_upper (show (0:ℝ) < 3/2 by norm_num)
  have hb := log_le_upper (show (0:ℝ) < 4/3 by norm_num)
  have he : Real.log 2 = Real.log (3/2) + Real.log (4/3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  unfold lower
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  norm_num [upper] at ha hb
  linarith only [ha,hb,he]

/-- A necessary tangent inequality at any positive displacement z. -/
lemma tangent {p z : ℝ} (hz : 0 < z)
    (h : ∀ k : ℕ, 0 < k → 2 + (k:ℝ) ≤ (2 / exp z)^p + (k:ℝ)*decay p (z/k)) :
    2 ≤ (2 / exp z)^p + z*(3*p/2) := by
  refine ge_of_tendsto (tendsto_const_nhds.add (slope_limit p hz)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  linarith only [h k hk]

lemma bound_of_tangent {p : ℝ} (hp : 1 ≤ p)
    (H : ∀ z : ℝ, 0 < z → 2 ≤ (2 / exp z)^p + z*(3*p/2)) :
    lower ≤ p := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp0 : 0 < p := by linarith
  have hl := Real.log_lt_log (by norm_num : (0:ℝ) < 3/2) (by norm_num : (3:ℝ)/2 < 2)
  let z := Real.log 2 - Real.log (3/2) / p
  have hz : 0 < z := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hp0]
    exact hl.trans_le (le_mul_of_one_le_right h2.le hp)
  have he : (2 / exp z)^p = 3/2 := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 2 / exp z),
      Real.log_div (by norm_num) (exp_pos _).ne',Real.log_exp]
    rw [show (Real.log 2 - z)*p = Real.log (3/2) by unfold z; field_simp; ring]
    exact Real.exp_log (by norm_num)
  have e := H z hz
  rw [he, show z*(3*p/2) = (Real.log 2*p - Real.log (3/2))*3/2 by unfold z; field_simp] at e
  exact (div_le_iff₀ h2).mpr (by linarith only [e])

#print axioms slope_limit
#print axioms lower_gt
#print axioms bound_of_tangent
end LogShapiro
