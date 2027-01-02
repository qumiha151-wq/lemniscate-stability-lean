module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! One passage from a curvature zero to a neighbourhood of the unit circle.
The speed at the starting point need not be bounded. -/
public noncomputable section
open Set MeasureTheory
namespace FiveQuestions.Passage

def coeff (a : ℝ) := a^2/4

def psi (a u p : ℝ) :=
  a * (p^2 + (u-1)^2*((u^2+2*u+2)/4 + coeff a/8)) + coeff a*(u-1)*p

def margin (a u : ℝ) :=
  u + 3/4 - coeff a/2*(u^2+u+1/2) - (coeff a)^2/16

def cost (u f : ℝ) := (f-(u+1)/2)^2 + (u-1)^2*(u+3/4)

def rate (a u p f : ℝ) :=
  a*p*(f-(u+1)/2) + a*coeff a*(u-1)*p/4 +
      coeff a*(p^2+(u-1)*(f-u^3)/2)

theorem sign (u f : ℝ) :
    f^2-u*f-u^2+1 = cost u f + (f-u^3) := by
  unfold cost
  ring

theorem control {u : ℝ} (hu : -(1/2) ≤ u) (f : ℝ) :
    ((u-1)^2 + (f-u)^2)/8 ≤ cost u f := by
  unfold cost
  linarith only [mul_nonneg (show 0 ≤ u+1/2 by linarith) (sq_nonneg (u-1)),
    sq_nonneg (f-(u+1)/2), sq_nonneg (f-1), sq_nonneg (u-1)]

theorem square (a u p f : ℝ) :
    cost u f + rate a u p f =
       (f-(u+1)/2 + a*p/2 + coeff a*(u-1)/4)^2 + (u-1)^2 * margin a u := by
  unfold rate cost margin coeff
  ring

theorem wall (a u p : ℝ) :
    psi a u p =
      a*((p+a*(u-1)/8)^2 + (u-1)^2*((u^2+2*u+2)/4 + coeff a/16)) := by
  unfold psi coeff
  ring

theorem inside {a u v : ℝ} (hl : -(1/2) ≤ u) (hr : u ≤ v)
    (h₁ : 0 ≤ margin a (-(1/2))) (h₂ : 0 ≤ margin a v) :
    0 ≤ margin a u := by
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)
  have he : 0 ≤ (v+1/2)*margin a u := by
    unfold margin coeff at *
    linarith only [mul_nonneg (sub_nonneg.mpr hr) h₁,
      mul_nonneg (sub_nonneg.mpr hl) h₂,
      mul_nonneg (mul_nonneg (sq_nonneg a) h) (show 0 ≤ v+1/2 by linarith)]
  by_cases hv : 0 < v+1/2
  · exact nonneg_of_mul_nonneg_right he hv
  · rw [show u = -(1/2) by linarith]
    exact h₁

theorem left {a : ℝ} (ha : 0 < a) (ha' : a ≤ 15/8) :
    0 ≤ margin a (-(1/2)) := by
  have hc : 0 ≤ coeff a := by unfold coeff; positivity
  have hb : coeff a ≤ 225/256 := by
    unfold coeff
    nlinarith only [ha,ha']
  unfold margin
  nlinarith only [hc,hb]

theorem small_start {p : ℝ} (hl : p ≤ 3/2) :
    2*p + (1+p)/100 + 1/100 ≤ psi (15/8) 0 p := by
  unfold psi coeff
  linarith only [sq_nonneg (p-737/960), hl]

theorem small_wall (p : ℝ) :
    31/10 ≤ psi (15/8) (37/20) p := by
  rw [wall]
  unfold coeff
  linarith only [sq_nonneg (p+15/8*(37/20-1)/8)]

theorem large_margin {a v : ℝ} (ha : 0 < a) (hb : a ≤ 3/2)
    (hv : 3 ≤ v) (he : a*v = 9/2) : 0 ≤ margin a v := by
  have h₁ : coeff a*v^2 = 81/16 := by
    unfold coeff
    linarith only [congrArg (fun x : ℝ => (a*v+9/2)*x) he]
  have h₂ : coeff a*v ≤ 27/16 := by
    unfold coeff
    linarith only [congrArg (fun x : ℝ => a*x) he,hb]
  have h₃ : coeff a ≤ 9/16 := by unfold coeff; nlinarith
  have h₄ : 0 ≤ coeff a := by unfold coeff; positivity
  unfold margin
  nlinarith only [h₁,h₂,h₃,h₄,hv]

theorem large_start {p a : ℝ} (hp : 3/2 ≤ p) (ha : 0 < a) (hb : a ≤ 3/2)
    (he : a*p = 9/4) : 2*p + (1+p)/100 + 1/100 ≤ psi a 0 p := by
  unfold psi coeff
  linarith only [hp,ha,hb,congrArg (fun x : ℝ => x*p) he,
       congrArg (fun x : ℝ => a*x) he,mul_nonneg ha.le (sq_nonneg a)]

theorem large_wall {a v : ℝ} (ha : 0 < a) (hv : 3 ≤ v)
    (he : a*v = 9/2) (p : ℝ) : 4*v ≤ psi a v p := by
  rw [wall]
  have hc : 0 ≤ coeff a := by unfold coeff; positivity
  have hx : 4 ≤ (v-1)^2 := by nlinarith
  have hy : v^2/4 ≤ (v^2+2*v+2)/4 + coeff a/16 := by linarith only [hv,hc]
  have hz := mul_le_mul_of_nonneg_left
    (mul_le_mul hx hy (by positivity) (sq_nonneg (v-1))) ha.le
  linarith only [hz,congrArg (fun x : ℝ => x*v) he,
    mul_nonneg ha.le (sq_nonneg (p+a*(v-1)/8)),hv]

/-- Select both a multiplier and a level, before inspecting the path. -/
theorem choose (p : ℝ) :
    ∃ a v : ℝ, 0 < a ∧ a ≤ 15/8 ∧ 3/2 ≤ v ∧ 0 ≤ margin a v ∧
      2*p+(1+p)/100+1/100 ≤ psi a 0 p ∧
      ∀ y, 2*p+(1+p)/100+1/100 ≤ psi a v y := by
  rcases le_or_gt p (3/2) with h|h
  · refine ⟨15/8,37/20,by norm_num,le_rfl,by norm_num,?_,small_start h,?_⟩
    · norm_num [margin,coeff]
    · intro y
      linarith only [small_wall y,h]
  · have hp' : 0 < p := by linarith only [h]
    let a := (9/4)/p
    have ha : 0 < a := by unfold a; positivity
    have hb : a ≤ 3/2 := (div_le_iff₀ hp').mpr (by linarith only [h])
    have he : a*p = 9/4 := div_mul_cancel₀ _ hp'.ne'
    have hv : 3 ≤ 2*p := by linarith only [h]
    have he' : a*(2*p) = 9/2 := by linarith only [he]
    refine ⟨a,2*p,ha,by linarith,by linarith,large_margin ha hb hv he',
      large_start h.le ha hb he,?_⟩
    intro y
    linarith only [large_wall ha hv he' y,h]

theorem finish {a u p : ℝ} (ha : 0 < a) (hb : a ≤ 15/8)
    (hu : |u-1| ≤ 1/100) (hp : |p| ≤ 1/100) :
    psi a u p ≤ 1/100 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  obtain ⟨pl,pr⟩ := abs_le.mp hp
  have hae : a ≤ 2 := by linarith only [hb]
  have hc : coeff a ≤ 1 := by
    unfold coeff
    nlinarith only [ha,hae]
  have hd : (p+a*(u-1)/8)^2 ≤ (1/50 : ℝ)^2 := by
    have l := mul_le_mul_of_nonneg_left hl ha.le
    have r := mul_le_mul_of_nonneg_left hr ha.le
    have x : -(1/50) ≤ p+a*(u-1)/8 := by linarith
    have y : p+a*(u-1)/8 ≤ 1/50 := by linarith
    nlinarith only [x,y]
  have hq : (u-1)^2 ≤ (1/100:ℝ)^2 := by nlinarith only [hl,hr]
  have hs : (u^2+2*u+2)/4 + coeff a/16 ≤ 3 := by
    nlinarith only [hc,hq,hl,hr]
  rw [wall]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add hd ((mul_le_mul_of_nonneg_left hs (sq_nonneg (u-1))).trans
      (mul_le_mul_of_nonneg_right hq (by norm_num)))) ha.le)
  linarith only [hae]

theorem derivative {u p : ℝ → ℝ} {x f : ℝ}
    (hu : HasDerivAt u (p x) x) (hp : HasDerivAt p ((f - u x^3)/2) x) (a : ℝ) :
    HasDerivAt (fun s => psi a (u s) (p s)) (rate a (u x) (p x) f) x := by
  have ht := ((((hu.pow 2).add (hu.const_mul 2)).add_const 2).div_const 4).add_const
    (coeff a/8)
  have hz := (hp.pow 2).add (((hu.sub_const 1).pow 2).mul ht)
  unfold psi rate
  convert (hz.const_mul a).add (((hu.sub_const 1).const_mul (coeff a)).mul hp) using 1
  <;> first | rfl | (simp only [Pi.add_apply,Pi.pow_apply]; ring)

theorem last_level {u : ℝ → ℝ} {s t v : ℝ}
    (hc : Continuous u) (hst : s ≤ t) (ht : u t < v) :
    ∃ r ∈ Icc s t, (r = s ∨ u r = v) ∧ ∀ x ∈ Icc r t, u x ≤ v := by
  have hx (x : ℝ) (h : x ≤ t) (hv : v < u x) :
      ∃ z ∈ Icc x t, u z = v :=
    intermediate_value_Icc' h hc.continuousOn ⟨ht.le,hv.le⟩
  by_cases h : (Icc s t ∩ {x | u x = v}).Nonempty
  · obtain ⟨r,hr,hm⟩ := (isCompact_Icc.inter_right
      (isClosed_eq hc continuous_const)).exists_isGreatest h
    refine ⟨r,hr.1,Or.inr hr.2,?_⟩
    intro x hxt
    by_contra! hv
    obtain ⟨z,hz,he⟩ := hx x hxt.2 hv
    have hzr := hm (show z ∈ Icc s t ∩ {w | u w = v} from
      ⟨⟨hr.1.1.trans (hxt.1.trans hz.1),hz.2⟩,he⟩)
    rw [le_antisymm hz.1 (hzr.trans hxt.1),he] at hv
    exact lt_irrefl _ hv
  · refine ⟨s,⟨le_rfl,hst⟩,Or.inl rfl,?_⟩
    intro x hxt
    by_contra! hv
    obtain ⟨z,hz,he⟩ := hx x hxt.2 hv
    exact h ⟨z,⟨hxt.1.trans hz.1,hz.2⟩,he⟩

/-- Full one-sided estimate. The path may pass above the chosen level
arbitrarily often, or dip below zero within the allowed strip. -/
theorem calibrated {u p f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hu : Continuous u) (hp : Continuous p) (hf : Continuous f)
    (hi : ∀ x ∈ Icc s t, -(1/2) ≤ u x ∧ HasDerivAt u (p x) x ∧
      HasDerivAt p ((f x-u x^3)/2) x)
    (hz : u s = 0)
    (hut : |u t-1| ≤ 1/100) (hpt : |p t| ≤ 1/100)
    {C : ℝ}
    (hChoice : ∃ a v : ℝ, 0 < a ∧ a ≤ 15/8 ∧ 3/2 ≤ v ∧ 0 ≤ margin a v ∧
      C ≤ psi a 0 (p s) ∧ ∀ y, C ≤ psi a v y) :
    C-1/100 ≤ ∫ x in s..t, cost (u x) (f x) := by
  obtain ⟨a,v,ha,hb,hv,hg,hz',hw⟩ := hChoice
  have ht : u t < v := by linarith only [hv,(abs_le.mp hut).2]
  obtain ⟨r,hr,hr',hmax⟩ := last_level hu hst ht
  have hψ : C ≤ psi a (u r) (p r) := by
    rcases hr' with h|h
    · rw [h,hz]
      exact hz'
    · rw [h]
      exact hw _
  have hc : Continuous (fun x => cost (u x) (f x)) := by
    unfold cost
    exact ((hf.sub ((hu.add continuous_const).div_const _)).pow _).add
      (((hu.sub continuous_const).pow _).mul (hu.add continuous_const))
  have hd : Continuous (fun x => rate a (u x) (p x) (f x)) := by
    unfold rate
    exact ((((continuous_const.mul hp).mul (hf.sub
      ((hu.add continuous_const).div_const _))).add
      ((continuous_const.mul (hu.sub continuous_const) |>.mul hp).div_const _))).add
        (continuous_const.mul ((hp.pow _).add
          (((hu.sub continuous_const).mul (hf.sub (hu.pow _))).div_const _)))
  have he (x : ℝ) (hx : x ∈ Icc r t) : x ∈ Icc s t := ⟨hr.1.trans hx.1,hx.2⟩
  have hder (x : ℝ) (hx : x ∈ uIcc r t) :
      HasDerivAt (fun y => psi a (u y) (p y)) (rate a (u x) (p x) (f x)) x := by
    rw [uIcc_of_le hr.2] at hx
    exact derivative (hi x (he x hx)).2.1 (hi x (he x hx)).2.2 a
  have h₁ := intervalIntegral.integral_nonneg (μ := volume) hr.2 (f := fun x =>
      cost (u x) (f x) + rate a (u x) (p x) (f x)) (by
    intro x hx
    rw [square]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (inside (hi x (he x hx)).1 (hmax x hx) (left ha hb) hg)))
  rw [intervalIntegral.integral_add (hc.intervalIntegrable r t) (hd.intervalIntegrable r t),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hd.intervalIntegrable r t)] at h₁
  have h₂ := intervalIntegral.integral_nonneg (μ := volume) hr.1 (f := fun x => cost (u x) (f x))
    (by
      intro x hx
      exact le_trans (by positivity) (control (hi x ⟨hx.1,hx.2.trans hr.2⟩).1 (f x)))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable s r)
      (hc.intervalIntegrable r t)]
  linarith only [h₁,h₂,hψ,finish ha hb hut hpt]

/-- Full one-sided estimate. The path may pass above the chosen level
arbitrarily often, or dip below zero within the allowed strip. -/
theorem passage {u p f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hu : Continuous u) (hp : Continuous p) (hf : Continuous f)
    (hi : ∀ x ∈ Icc s t, -(1/2) ≤ u x ∧ HasDerivAt u (p x) x ∧
      HasDerivAt p ((f x-u x^3)/2) x)
    (hz : u s = 0)
    (hut : |u t-1| ≤ 1/100) (hpt : |p t| ≤ 1/100) :
    2*p s+(1+p s)/100 ≤ ∫ x in s..t, cost (u x) (f x) := by
  have h := calibrated hst hu hp hf hi hz hut hpt (choose (p s))
  linarith only [h]

theorem combine {q p w : ℝ} (h : 2*p+(w+p)/100 ≤ q) :
    q/201 + 2*w/201 ≤ q-2*p := by linarith only [h]

/-- Along a rotating similarity profile, its density has this primitive. -/
theorem soliton {u p f g : ℝ → ℝ} {x b : ℝ}
    (hu : HasDerivAt u (p x) x)
    (hp : HasDerivAt p ((f x-u x^3)/2) x)
    (hf : HasDerivAt f (u x*g x-2*b) x)
    (hg : HasDerivAt g (1-u x*f x) x) :
    HasDerivAt (fun t => 2*p t*f t-u t^2*g t+4*b*u t+g t)
      (f x^2-u x*f x-u x^2+1) x := by
  convert ((((hp.const_mul 2).mul hf).sub ((hu.pow 2).mul hg)).add
    (hu.const_mul (4*b))).add hg using 1
  <;> first | rfl | (simp only [Pi.pow_apply]; ring)

/-! The same proof with a larger target controls the opposite current. -/

def lower (p : ℝ) := 4*p + (if 7/2 ≤ p then 3 else (-3)) + 1/50

theorem low (p : ℝ) (hp : p ≤ 4) :
    lower p ≤ psi (3/2) 0 p ∧ ∀ y, lower p ≤ psi (3/2) 3 y := by
  constructor
  · unfold lower psi coeff
    split
    · rename_i h
      linarith only [h,sq_nonneg (p-7/2)]
    · linarith only [sq_nonneg (p-73/48)]
  · intro y
    rw [wall]
    unfold lower coeff
    split <;> linarith only [hp,sq_nonneg (y+3/2*(3-1)/8)]

theorem high_margin {a p : ℝ} (hp : 4 ≤ p) (ha : 0 < a) (hb : a ≤ 5/4)
    (he : a*p = 5) : 0 ≤ margin a p := by
  have h₁ : coeff a*p^2 = 25/4 := by
    unfold coeff
    linarith only [congrArg (fun x : ℝ => (a*p+5)*x) he]
  have h₂ : coeff a*p ≤ 25/16 := by
    unfold coeff
    linarith only [congrArg (fun x : ℝ => a*x) he,hb]
  have h₃ : coeff a ≤ 25/64 := by unfold coeff; nlinarith
  have h₄ : 0 ≤ coeff a := by unfold coeff; positivity
  unfold margin
  nlinarith only [h₁,h₂,h₃,h₄,hp]

theorem high {a p : ℝ} (hp : 4 ≤ p) (ha : 0 < a) (hb : a ≤ 5/4)
    (he : a*p = 5) :
    lower p ≤ psi a 0 p ∧ ∀ y, lower p ≤ psi a p y := by
  have h : 7/2 ≤ p := by linarith only [hp]
  unfold lower
  rw [if_pos h]
  constructor
  · unfold psi coeff
    linarith only [hp,ha,hb,congrArg (fun x : ℝ => x*p) he,
       congrArg (fun x : ℝ => a*x) he,mul_nonneg ha.le (sq_nonneg a)]
  · intro y
    rw [wall]
    have hc : 0 ≤ coeff a := by unfold coeff; positivity
    have hx : 9 ≤ (p-1)^2 := by nlinarith
    have hy : p^2/4 ≤ (p^2+2*p+2)/4 + coeff a/16 := by linarith only [hp,hc]
    have hz := mul_le_mul_of_nonneg_left
      (mul_le_mul hx hy (by positivity) (sq_nonneg _)) ha.le
    linarith only [hz,congrArg (fun x : ℝ => x*p) he,
      mul_nonneg ha.le (sq_nonneg (y+a*(p-1)/8)),hp]

theorem select_barrier (p : ℝ) :
    ∃ a v : ℝ, 0 < a ∧ a ≤ 15/8 ∧ 3 ≤ v ∧ 0 ≤ margin a v ∧
      lower p ≤ psi a 0 p ∧ ∀ y, lower p ≤ psi a v y := by
  rcases le_or_gt p 4 with h|h
  · refine ⟨3/2,3,by norm_num,by norm_num,le_rfl,?_,low p h⟩
    norm_num [margin,coeff]
  · have hp : 0 < p := by linarith only [h]
    let a := 5/p
    have ha : 0 < a := by unfold a; positivity
    have hb : a ≤ 5/4 := (div_le_iff₀ hp).mpr (by linarith only [h])
    have he : a*p = 5 := div_mul_cancel₀ _ hp.ne'
    refine ⟨a,p,ha,by linarith,by linarith,high_margin h.le ha hb he,high h.le ha hb he⟩

/-- Full one-sided estimate. The path may pass above the chosen level
arbitrarily often, or dip below zero within the allowed strip. -/
theorem entrance {u p f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hu : Continuous u) (hp : Continuous p) (hf : Continuous f)
    (hi : ∀ x ∈ Icc s t, -(1/2) ≤ u x ∧ HasDerivAt u (p x) x ∧
      HasDerivAt p ((f x-u x^3)/2) x)
    (hz : u s = 0)
    (hut : |u t-1| ≤ 1/100) (hpt : |p t| ≤ 1/100) :
    lower (p s)-1/100 ≤ ∫ x in s..t, cost (u x) (f x) := by
  apply calibrated hst hu hp hf hi hz hut hpt
  obtain ⟨a,v,ha,hb,hv,hg,hz',hw⟩ := select_barrier (p s)
  exact ⟨a,v,ha,hb,by linarith,hg,hz',hw⟩

/-- Transfer a lower bound for the positive flux to the negative flux.
Only the relation between the fluxes at a crossing is needed. -/
theorem transfer {p J K : ℝ} (hd : J - K = 2*p)
    (hj : lower p - 1/100 ≤ 2*J) :
    -(3/2) < K ∧ (7/2 ≤ p → 3/2 < K) ∧ (17/2 < J → 3/2 < K) := by
  unfold lower at hj
  split at hj
  · refine ⟨by linarith,fun _ => by linarith,fun _ => by linarith⟩
  · rename_i h
    refine ⟨by linarith,fun h' => (h h').elim,fun h' => by linarith⟩

#print axioms sign
#print axioms control
#print axioms square
#print axioms wall
#print axioms inside
#print axioms left
#print axioms small_start
#print axioms small_wall
#print axioms large_margin
#print axioms large_start
#print axioms large_wall
#print axioms choose
#print axioms finish
#print axioms derivative
#print axioms last_level
#print axioms calibrated
#print axioms passage
#print axioms combine
#print axioms soliton
#print axioms low
#print axioms high_margin
#print axioms high
#print axioms select_barrier
#print axioms entrance
#print axioms transfer
end FiveQuestions.Passage
