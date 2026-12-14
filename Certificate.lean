import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace LogShapiro
set_option maxHeartbeats 60000000

def numerator (a b c : ℝ) : ℝ :=
  222*a^6*b^2 + 444*a^6*b*c + 222*a^6*c^2 + 788*a^5*b^3
  + 1412*a^5*b^2*c + 440*a^5*b*c^2 - 112*a^5*c^3 + 874*a^4*b^4
  + 845*a^4*b^3*c - 1231*a^4*b^2*c^2 - 1025*a^4*b*c^3 - 111*a^4*c^4
  + 247*a^3*b^5 - 950*a^3*b^4*c - 3265*a^3*b^3*c^2 - 1683*a^3*b^2*c^3
  + 14*a^3*b*c^4 + 61*a^3*c^5 - 47*a^2*b^6 - 735*a^2*b^5*c
  - 1527*a^2*b^4*c^2 + 127*a^2*b^3*c^3 + 934*a^2*b^2*c^4 + 256*a^2*b*c^5
  + 17*a*b^7 + 126*a*b^6*c + 429*a*b^5*c^2 + 1271*a*b^4*c^3
  + 1186*a*b^3*c^4 + 307*a*b^2*c^5 + 3*b^8 - 2*b^7*c
  - 4*b^6*c^2 + 158*b^5*c^3 + 233*b^4*c^4 + 76*b^3*c^5

def powerNumerator (a b c : ℝ) : ℝ :=
  17820*a^6*b^2 + 35640*a^6*b*c + 17820*a^6*c^2 + 59822*a^5*b^3
  + 96286*a^5*b^2*c + 16690*a^5*b*c^2 - 17086*a^5*c^3 + 70102*a^4*b^4
  + 46018*a^4*b^3*c - 110118*a^4*b^2*c^2 - 78778*a^4*b*c^3 - 3496*a^4*c^4
  + 34629*a^3*b^5 - 62113*a^3*b^4*c - 213306*a^3*b^3*c^2 - 92974*a^3*b^2*c^3
  + 12213*a^3*b*c^4 + 4751*a^3*c^5 + 7559*a^2*b^6 - 57791*a^2*b^5*c
  - 106658*a^2*b^4*c^2 + 17006*a^2*b^3*c^3 + 65763*a^2*b^2*c^4 + 18201*a^2*b*c^5
  + 373*a*b^7 - 12677*a*b^6*c + 3384*a*b^5*c^2 + 73340*a*b^4*c^3
  + 75443*a*b^3*c^4 + 21225*a*b^2*c^5 + 15*b^8 - 355*b^7*c
  + 7068*b^6*c^2 + 23708*b^5*c^3 + 23373*b^4*c^4 + 7103*b^3*c^5

-- y and z are the successive gaps after sorting.
private def Cone (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ f x y z

private theorem split_gap {f : ℝ → ℝ → ℝ → ℝ}
    (Y : Cone fun x y z => f x (y+z) z)
    (Z : Cone fun x y z => f x y (y+z)) : Cone f := by
  intro x y z hx hy hz
  rcases le_total z y with h|h
  · simpa only [sub_add_cancel] using Y x (y-z) z hx (sub_nonneg.mpr h) hz
  · have t := Z x y (z-y) hx hy (sub_nonneg.mpr h)
    change 0 ≤ f x y (y+(z-y)) at t
    rw [show y+(z-y) = z by ring] at t
    exact t

private theorem cover {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (f : ℝ → ℝ → ℝ → ℝ)
    (abc : Cone fun x y z => f x (x+y) (x+y+z))
    (acb : Cone fun x y z => f x (x+y+z) (x+y))
    (bac : Cone fun x y z => f (x+y) x (x+y+z))
    (bca : Cone fun x y z => f (x+y+z) x (x+y))
    (cab : Cone fun x y z => f (x+y) (x+y+z) x)
    (cba : Cone fun x y z => f (x+y+z) (x+y) x) :
    0 ≤ f a b c := by
  rcases le_total a b with hab|hba
  · rcases le_total b c with hbc|hcb
    · convert abc a (b-a) (c-b) ha (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc) using 2 <;> ring
    rcases le_total c a with hca|hac
    · convert cab c (a-c) (b-a) hc (sub_nonneg.mpr hca) (sub_nonneg.mpr hab) using 2 <;> ring
    · convert acb a (c-a) (b-c) ha (sub_nonneg.mpr hac) (sub_nonneg.mpr hcb) using 2 <;> ring
  · rcases le_total a c with hac|hca
    · convert bac b (a-b) (c-a) hb (sub_nonneg.mpr hba) (sub_nonneg.mpr hac) using 2 <;> ring
    rcases le_total c b with hcb|hbc
    · convert cba c (b-c) (a-b) hc (sub_nonneg.mpr hcb) (sub_nonneg.mpr hba) using 2 <;> ring
    · convert bca b (c-b) (a-c) hb (sub_nonneg.mpr hbc) (sub_nonneg.mpr hca) using 2 <;> ring

-- abc acb bacYY bacYZ bacZ bca cabY cabZY cabZZ cba
theorem numerator_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ numerator a b c := by
  refine cover ha hb hc numerator
    ?_ ?_ (split_gap (split_gap ?_ ?_) ?_)
    ?_ (split_gap ?_ (split_gap ?_ ?_)) ?_
  all_goals
    intro x y z hx hy hz
    unfold numerator
    ring_nf
    positivity

#print axioms numerator_nonneg

-- abc acbY acbZY acbZZ bacYYY bacYYZ bacYZ bacZ bca cabY cabZY cabZZY cabZZZ cba
theorem powerNumerator_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ powerNumerator a b c := by
  refine cover ha hb hc powerNumerator
    ?_ (split_gap ?_ (split_gap ?_ ?_)) (split_gap (split_gap (split_gap ?_ ?_) ?_) ?_)
    ?_ (split_gap ?_ (split_gap ?_ (split_gap ?_ ?_))) ?_
  all_goals
    intro x y z hx hy hz
    unfold powerNumerator
    ring_nf
    positivity

#print axioms powerNumerator_nonneg

end LogShapiro
