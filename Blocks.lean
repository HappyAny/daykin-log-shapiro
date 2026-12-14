import Power

noncomputable section
namespace LogShapiro
open Finset
set_option maxHeartbeats 3200000

/-- A uniform, uncorrected power inequality for all admissible cycles. -/
def Universal (p : ℝ) : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ), Cycle n x → (n : ℝ) ≤ powerSum n x p

namespace Blocks
abbrev V := ℝ × ℝ
def start (x : ℕ → ℝ) (i : ℕ) : V := (x i,x (i+1))
def valid (a b c : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < a+b ∧ 0 < b+c
def cost (p a b c : ℝ) := (ratio a b c)^p

inductive Walk (p : ℝ) : V → V → ℕ → ℝ → Prop where
  | nil (s : V) : Walk p s s 0 0
  | cons {a b c : ℝ} {t n w} (h : valid a b c) (tail : Walk p (b,c) t n w) :
      Walk p (a,b) t (n+1) (cost p a b c + w)

variable {p : ℝ} {s t u : V} {n m : ℕ} {w z : ℝ}

lemma Walk.join (P : Walk p s t n w) (Q : Walk p t u m z) :
    Walk p s u (n+m) (w+z) := by
  induction P with
  | nil => simpa using Q
  | cons h _ ih =>
    rw [Nat.succ_add, add_assoc]
    exact .cons h (ih Q)

lemma oneStep {a b c : ℝ} (h : valid a b c) :
    Walk p (a,b) (b,c) 1 (cost p a b c) := by
  simpa using Walk.cons h (Walk.nil (p := p) (b,c))

lemma Walk.realize (P : Walk p s t n w) :
    ∃ x : ℕ → ℝ, start x 0 = s ∧ start x n = t ∧
      (∀ i < n, valid (x i) (x (i+1)) (x (i+2))) ∧ w = powerSum n x p := by
  induction P with
  | nil s =>
    refine ⟨fun i => if i = 0 then s.1 else s.2, ?_⟩
    simp [start,powerSum]
  | @cons a b c t n w h _ ih =>
    obtain ⟨x,h0,hn,hx,hw⟩ := ih
    simp only [start,Prod.mk.injEq] at h0
    obtain ⟨rfl,rfl⟩ := h0
    let y : ℕ → ℝ := fun i => match i with
      | 0 => a
      | j+1 => x j
    refine ⟨y,rfl,hn,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact h
      | succ j => exact hx j (Nat.lt_of_succ_lt_succ hi)
    · unfold powerSum at hw ⊢
      rw [sum_range_succ', add_comm, hw]
      rfl

lemma Walk.periodic (P : Walk p s s n w) (hn : 0 < n) :
    ∃ x : ℕ → ℝ, Cycle n x ∧ w = powerSum n x p := by
  obtain ⟨x,h0,hN,hx,hw⟩ := P.realize
  have hh := hN.trans h0.symm
  simp only [start, Prod.mk.injEq] at hh
  let y := fun i => x (i % n)
  have hy (i : ℕ) (hi : i < n+2) : y i = x i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi' : i < n
      · exact congrArg x (Nat.mod_eq_of_lt hi')
      have eq : y i = y (i-n) := congrArg x (Nat.mod_eq_sub_mod (le_of_not_gt hi'))
      rw [eq,ih (i-n) (by omega) (by omega)]
      rcases (show i = n ∨ i = n+1 by omega) with rfl|rfl
      · simpa using hh.1.symm
      · simpa using hh.2.symm
  have hY : Cycle n y := by
    refine ⟨hn,fun i => by simp [y],?_,?_⟩
    · intro i
      exact (hx (i%n) (Nat.mod_lt i hn)).1
    · intro i
      have e : y (i+1) = y (i%n+1) := congrArg x (Nat.mod_add_mod i n 1).symm
      have hi := Nat.mod_lt i hn
      rw [e,hy (i%n+1) (by omega)]
      exact (hx (i%n) hi).2.2.2.1
  have heq : powerSum n y p = powerSum n x p := by
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    unfold R
    rw [hy i (by omega),hy (i+1) (by omega),hy (i+2) (by omega)]
  exact ⟨y,hY,hw.trans heq.symm⟩

lemma Walk.bound (P : Walk p s s n w) (hn : 0 < n) (H : Universal p) :
    (n : ℝ) ≤ w := by
  obtain ⟨x,hx,hw⟩ := P.periodic hn
  rw [hw]
  exact H n x hx

def scale (a : ℝ) (s : V) : V := (a*s.1,a*s.2)

lemma Walk.scaled (P : Walk p s t n w) {k : ℝ} (hk : 0 < k) :
    Walk p (scale k s) (scale k t) n w := by
  induction P with
  | nil => exact .nil _
  | @cons a b c t n w h _ ih =>
    have he : cost p a b c = cost p (k*a) (k*b) (k*c) := by
      unfold cost ratio
      rw [← mul_add, show 2*(k*a) = k*(2*a) by ring, mul_div_mul_left _ _ hk.ne']
    rw [he]
    apply Walk.cons (c := k*c) _ ih
    obtain ⟨ha,hb,hc,hab,hbc⟩ := h
    exact ⟨by positivity,by positivity,by positivity,by rw [← mul_add]; positivity,
      by rw [← mul_add]; positivity⟩

lemma scale_one (s : V) : scale 1 s = s := by simp [scale]
lemma scale_mul (a b : ℝ) (s : V) : scale a (scale b s) = scale (a*b) s := by
  simp [scale,mul_assoc]

lemma Walk.geom {k : ℝ} (P : Walk p s (scale k s) n w) (hk : 0 < k) (j : ℕ) :
    Walk p s (scale (k^j) s) (n*j) (w*j) := by
  induction j with
  | zero => simp only [pow_zero, scale_one, mul_zero, Nat.cast_zero]; exact .nil _
  | succ j ih =>
    have h := ih.join (P.scaled (pow_pos hk j))
    rw [scale_mul, ← pow_succ] at h
    simpa only [Nat.mul_succ, Nat.cast_succ, mul_add, mul_one] using h

def spare : V := (1,0)
def dense (r : ℝ) : V := (1,r)
def unitCost (p r : ℝ) := (2/(r+r*r))^p
def overhead (p r : ℝ) := cost p 1 0 1 + cost p 0 1 r + (cost p 1 r 1 + cost p r 1 0)

variable {T r : ℝ}

lemma spareStep (hp : 0 < p) (hT : 0 < T) :
    Walk p spare (scale T spare) 2 ((2/T)^p) := by
  have h1 : valid 1 0 T := by unfold valid; repeat' first | apply And.intro | positivity
  have h2 : valid 0 T 0 := by unfold valid; repeat' first | apply And.intro | positivity
  have h := Walk.cons h1 (oneStep (p := p) h2)
  simpa [spare, scale, cost, ratio, Real.zero_rpow hp.ne'] using h

lemma denseStep (p : ℝ) (hr : 0 < r) :
    Walk p (dense r) (scale r (dense r)) 1 (unitCost p r) := by
  have h : valid 1 r (r*r) := by unfold valid; repeat' first | apply And.intro | positivity
  simpa [dense,scale,cost,ratio,unitCost] using oneStep (p := p) h

lemma closed (hp : 0 < p) (hT : 0 < T) (hr : 0 < r) {k : ℕ} (hs : T*r^k = 1) (j : ℕ) :
    Walk p spare spare ((2+k)*j+4)
      ((((2/T)^p + (k:ℝ)*unitCost p r) * j) + overhead p r) := by
  have h1 : Walk p spare (dense r) 2 (cost p 1 0 1 + cost p 0 1 r) := by
    refine .cons (c := 1) ?_ (oneStep (c := r) ?_)
    all_goals unfold valid; repeat' first | apply And.intro | positivity
  have h2 : Walk p (dense r) spare 2 (cost p 1 r 1 + cost p r 1 0) := by
    refine .cons (c := 1) ?_ (oneStep (c := 0) ?_)
    all_goals unfold valid; repeat' first | apply And.intro | positivity
  have a := (spareStep hp hT).geom hT j
  have b := h1.scaled (pow_pos hT j)
  have c := ((denseStep p hr).geom hr (k*j)).scaled (pow_pos hT j)
  have iden : T^j * r^(k*j) = 1 := by rw [pow_mul,← mul_pow,hs,one_pow]
  rw [scale_mul,iden,scale_one] at c
  have path := ((a.join b).join c).join h2
  convert path using 1
  · ring
  · simp only [overhead,Nat.cast_mul]
    ring

theorem necessary (hp : 0 < p) (H : Universal p)
    (hT : 0 < T) (hr : 0 < r) {k : ℕ} (hs : T*r^k = 1) :
    2 + (k:ℝ) ≤ (2/T)^p + (k:ℝ)*unitCost p r := by
  by_contra! h
  have hgap := sub_pos.mpr h
  obtain ⟨j,hj⟩ := exists_nat_gt ((overhead p r - 4) / (2 + (k:ℝ) - ((2/T)^p + (k:ℝ)*unitCost p r)))
  have hh := (div_lt_iff₀ hgap).mp hj
  have hw := (closed hp hT hr hs j).bound (by omega) H
  push_cast at hw
  linarith only [hh,hw]

#print axioms Walk.bound
#print axioms closed
#print axioms necessary
end Blocks
end LogShapiro
