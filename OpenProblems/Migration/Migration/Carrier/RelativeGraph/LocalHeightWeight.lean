import Migration.Carrier.RelativeGraph.ImmersedComparison

/-! # A compact observation cutoff with a stress-controlled growth rate -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RelativeGraph

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}

/-- The high power makes two derivatives affordable even near the
moving edge. Outside u>3/4 the cutoff is exactly zero. -/
def chip (u : ℝ) := max (4*u-3) 0

theorem chip_nn (u : ℝ) : 0≤chip u := le_max_right _ _
theorem chip_le (h : u≤1) : chip u≤1 := max_le (by linarith) zero_le_one
theorem chip_off (h : u≤3/4) : chip u=0 := max_eq_right (by linarith)
theorem chip_one : chip 1=1 := by norm_num [chip]

theorem square_chip {f : ℝ → ℝ} (d : HasDerivAt f v x) :
    HasDerivAt (fun y => chip (f y)^2) (8*chip (f x)*v) x := by
  apply ((positive_square _).comp x (((d.const_mul 4).sub_const 3))).congr_deriv
  unfold chip
  ring

theorem root_power {f : ℝ → ℝ} (d : HasDerivAt f v x) :
    HasDerivAt (fun y => (chip (f y)^200)^2) (1600*chip (f x)^399*v) x := by
  simp_rw [← pow_mul,show 200*2=(2:ℕ)*200 by decide,pow_mul]
  apply ((square_chip d).pow 200).congr_deriv
  norm_num [Pi.pow_apply]
  ring

theorem chip_factor (x : ℝ) : (4*x-3)*chip x=chip x^2 := by
  unfold chip
  rcases le_total (4*x-3) 0 with j|j
  · rw [max_eq_right j]; ring
  rw [max_eq_left j]; ring

theorem slope_power {f : ℝ → ℝ} (d : HasDerivAt f v x) :
    HasDerivAt (fun y => chip (f y)^399) (1596*chip (f x)^398*v) x := by
  have e : (fun y => chip (f y)^399) =
      fun y => (4*f y-3)*(chip (f y)^2)^199 := by
    funext y
    linear_combination -chip (f y)^397 * chip_factor (f y)
  rw [e]
  apply ((((d.const_mul 4).sub_const 3)).mul ((square_chip d).pow 199)).congr_deriv
  norm_num [Pi.pow_apply]
  linear_combination 1592*chip (f x)^396*v * chip_factor (f x)

end

/-! ## The truncated weight satisfies the material cutoff conditions -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}

def localize (w : ℝ → Window) (δ : ℝ) : Cut where
  a t s := chip ((w t).u s)^200
  e t s := δ^88*chip ((w t).u s)
  i t s := 1600*chip ((w t).u s)^399*(w t).du s
  j t s := 1600*(1596*chip ((w t).u s)^398*(w t).du s)*(w t).du s +
    1600*chip ((w t).u s)^399*(w t).ddu s
  N t s := 1600*chip ((w t).u s)^399*(w t).η s

theorem inactive (δ : ℝ) (z : (w t).u s ≤ 3/4) : (localize w δ).Off t s := by
  simp [Cut.Off,localize,chip_off z]

theorem center_value (δ : ℝ) (z : (w t).u s = 1) : (localize w δ).a t s=1 := by
  simp [localize,z,chip_one]

theorem transported (h : Watch M w S a) (δ : ℝ) : (localize w δ).Moves M S := by
  have c : Joint (fun t s => chip ((w t).u s)) :=
    ((h.cu.const_mul 4).sub continuous_const).max continuous_const
  refine ⟨c.pow 200,c.const_mul (δ^88),((c.pow 399).const_mul _).mul h.cdu,
    ((c.pow 399).const_mul _).mul h.cn,?_,?_,?_,?_⟩
  · intro t ht s
    simp only [Cut.W,localize,(h.win t ht).pu s]
  · exact fun t ht s => root_power ((h.win t ht).d0 s)
  · intro t ht s
    have k := h.win t ht
    exact ((slope_power (k.d0 s)).const_mul 1600).mul (k.d1 s)
  intro t ht q
  apply (root_power (h.move t ht q)).congr_deriv
  dsimp only [localize,Window.dot]
  ring

end

/-! ## Recover the two powers lost at the cutoff edge -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}

/-- A fixed numerical smallness condition used only to compare powers. -/
structure Tiny (δ : ℝ) : Prop where
  pos : 0<δ
  small : 2560000*δ≤1

namespace Tiny
variable (h : Tiny δ)
include h

theorem unit : δ≤1 := by linarith only [h.pos,h.small]
theorem triple : δ^3∈Icc (0:ℝ) 1 :=
  ⟨pow_nonneg h.pos.le _,pow_le_one₀ h.pos.le h.unit⟩

set_option maxRecDepth 4096 in
theorem margin (p : 0≤x) (q : x≤1) :
    1600*δ*x^399 ≤ x^200*(x^200+δ^88*x) ∧
    (1600*δ)^2*x^398 ≤ x^200*(x^200+δ^88*x) := by
  have d := h.pos
  rcases le_total (1600*δ) x with b|b
  · have e : x^400≤x^200*(x^200+δ^88*x) := by
      rw [show x^400=x^200*x^200 by ring]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right b (by positivity : 0≤x^399))
        ((show x*x^399=x^400 by ring).le.trans e)
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 2)
      (by positivity : 0≤x^398)) ((show x^2*x^398=x^400 by ring).le.trans e)
  have f : 1600*δ ≤ 1 := by linarith only [d,h.small]
  have k : x^2 ≤ δ := by
    apply (pow_le_pow_left₀ p b 2).trans
    nlinarith only [mul_le_mul_of_nonneg_right h.small d.le]
  have m : x^176 ≤ δ^88 := by
    rw [show (176:ℕ)=2*88 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) k 88
  have l : x^398 ≤ x^200*(x^200+δ^88*x) := by
    have j : x^197≤δ^88 :=
      (pow_le_pow_of_le_one p q (by decide : 176≤197)).trans m
    calc
      _ = x^200*(x^197*x) := by ring
      _ ≤ x^200*(δ^88*x) := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  exact ⟨(mul_le_of_le_one_left (by positivity) f).trans
    ((pow_le_pow_of_le_one p q (by decide : 398≤399)).trans l),
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) f)).trans l⟩

end Tiny

end

/-! ## Small first and second derivatives of the moving cutoff -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
namespace Tiny
variable (h : Tiny δ)
include h
set_option maxRecDepth 4096

theorem first (p : 0≤x) (q : x≤1) (e : |u|≤δ^4) :
    |1600*x^399*u| ≤ δ^3*x^200*(x^200+δ^88*x) := by
  have d := h.pos
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤1600*x^399)]
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0≤1600*x^399)).trans
  linear_combination δ^3*(h.margin p q).1

theorem second (p : 0≤x) (q : x≤1) (e : |u|≤δ^4) (z : δ^3≤m)
    (f : |v|≤4*(δ^4)^2+δ^4*m) :
    |1600*(1596*x^398*u)*u+1600*x^399*v| ≤ 128*m*x^200*(x^200+δ^88*x) := by
  have d := h.pos
  have k : 0≤m := (h.triple.1).trans z
  have a := h.unit
  have b : δ^6 + 4*δ^7 + δ^3*m ≤ 128*m := by
    linarith only [k,z,mul_le_of_le_one_left k h.triple.2,
      pow_le_pow_of_le_one d.le a (by decide : 3≤6),pow_le_pow_of_le_one d.le a (by decide : 3≤7)]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg p,abs_of_nonneg (by norm_num : (0:ℝ)≤1600),
    abs_of_nonneg (by norm_num : (0:ℝ)≤1596)]
  calc
    _ ≤ 1600*(1600*x^398*δ^4)*δ^4+1600*x^399*(4*(δ^4)^2+δ^4*m) := by
      gcongr; norm_num
    _ ≤ _ := by
      obtain ⟨i,j⟩ := h.margin p q
      linear_combination δ^6*j + (4*δ^7+δ^3*m)*i + (x^200*(x^200+δ^88*x))*b

end Tiny

end

/-! ## A nonnegative rate controlled by the same stress integrals -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}

/-- The two factors will be estimated in L², using the weighted free
dissipation and a combination of bending and local length, respectively. -/
def rate (p : Jet) (U : Window) (b s : ℝ) :=
  16*(U.u s^2*|p.F s|)*(U.Q s*(|p.k s|+b))

theorem rate_cont (h : Valid p U L a) (b : ℝ) : Continuous (rate p U b) :=
  (continuous_const.mul ((h.cu.pow 2).mul p.cF.abs)).mul
    (h.cQ.mul (p.ck.abs.add continuous_const))

theorem rate_nn (p : Jet) (U : Window) (k : 0≤b) (s : ℝ) : 0≤rate p U b s := by
  have e : 0≤U.Q s := le_max_right _ _
  unfold rate
  positivity

theorem rate_on (p : Jet) (k : 0≤b) (e : 3/4≤U.u s) :
    |p.F s| *(|p.k s|+b) ≤ rate p U b s := by
  have r : 1/4≤U.Q s := (show 1/4≤U.u s-1/2 by linarith).trans (le_max_left _ _)
  have j : 1≤16*U.u s^2*U.Q s := by
    have c : 1/4≤U.u s^2 := by nlinarith
    exact (show (1:ℝ)=16*(1/4)*(1/4) by norm_num).le.trans (by gcongr)
  unfold rate
  linear_combination (|p.F s| *(|p.k s|+b))*j

theorem chip_mass (U : Window) (s : ℝ) : chip (U.u s)^2 ≤ 16*U.φ s := by
  have r : chip (U.u s) ≤ 4*U.Q s := by
    exact max_le (by linarith only [show U.u s-1/2≤U.Q s from le_max_left _ _])
      (mul_nonneg (by norm_num) (le_max_right _ _))
  rw [Window.φ,show (16:ℝ)=4^2 by norm_num,←mul_pow]
  exact pow_le_pow_left₀ (chip_nn _) r 2

theorem chip_stress (h : Valid p U L a) (s : ℝ) : chip (U.u s)^2 ≤ 8*U.W s := by
  rcases le_or_gt (U.u s) (3/4) with k|k
  · rw [chip_off k,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (by norm_num) (h.W_pos s).le
  apply (pow_le_one₀ (chip_nn _) (chip_le (h.unit s).2)).trans
  have z : (1/2:ℝ)^3 ≤ U.W s := pow_le_pow_left₀ (by norm_num) (by linarith : 1/2≤U.u s) 3
  linarith only [z]

end

/-! ## Actual cutoff derivative bounds on the ordinary flow -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
namespace Tiny
variable (h : Tiny δ) (d : Watch M w S (δ^4))
include h d
set_option maxRecDepth 4096

theorem slopes (ht : t∈Icc 0 S) (s : ℝ) :
    |(localize w δ).i t s| ≤ δ^3*(localize w δ).a t s*((localize w δ).a t s+(localize w δ).e t s) ∧
    |(localize w δ).N t s| ≤ δ^3*(localize w δ).a t s*((localize w δ).a t s+(localize w δ).e t s) := by
  have i := d.win t ht
  have r := i.unit s
  have k := mul_le_of_le_one_right i.scale.le (pow_le_one₀ r.1.le r.2 (n:=2))
  exact ⟨h.first (chip_nn _) (chip_le r.2) ((i.ds s).trans k),
    h.first (chip_nn _) (chip_le r.2) ((i.dn s).trans k)⟩

theorem unit_slope (ht : t∈Icc 0 S) (s : ℝ) :
    |(localize w δ).i t s| ≤ (localize w δ).a t s*((localize w δ).a t s+(localize w δ).e t s) := by
  have a : 0≤(localize w δ).a t s := pow_nonneg (chip_nn _) _
  have e : 0≤(localize w δ).e t s := mul_nonneg (by positivity) (chip_nn _)
  exact (h.slopes d ht s).1.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left a h.triple.2) (add_nonneg a e))

theorem on_window (ht : t∈Icc 0 S) (z : δ^3≤m)
    (i : 3/4 < (w t).u s) (k : |M.K t s|≤m) :
    (localize w δ).Active M t s (δ^3) m (rate (M.p t) (w t) (δ^3)) := by
  obtain ⟨p,n⟩ := h.slopes d ht s
  refine ⟨pow_nonneg (chip_nn _) _,mul_nonneg (by positivity) (chip_nn _),
    p,n,?_,k,rate_on _ h.triple.1 i.le⟩
  have u := d.win t ht
  have a := u.unit s
  have f := pow_le_one₀ a.1.le a.2 (n:=2)
  have g := pow_le_one₀ a.1.le a.2 (n:=3)
  have r := mul_le_of_le_one_right u.scale.le f
  refine h.second (chip_nn _) (chip_le a.2) ((u.ds s).trans r) z ((u.dss s).trans ?_)
  exact add_le_add (mul_le_of_le_one_right (by positivity) g)
    (mul_le_mul r k (abs_nonneg _) u.scale.le)

end Tiny

end

/-! ## Local bending excludes active short curves -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}

/-- If the support is reached, there is enough arclength for the
one-dimensional pointwise estimate. This also works for turning zero. -/
theorem long_enough (h : Valid p U L a) (d : a≤1) (r : U.P p L < 1/64) (e : 3/4<U.u s) :
    1≤L := by
  by_contra! l
  have a0 := h.scale
  have k := h.u_pos s
  have f : L ≤ 1/(a*U.u s) := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_one₀ l.le (by positivity) (mul_le_one₀ d k.le (h.unit s).2)
  have pk : Function.Periodic (fun s => p.k s^2) L :=
    fun s => congrArg (· ^ 2) (h.period s)
  have b := h.portion p.ck h.period h.pos.le le_rfl f
  rw [pk.intervalIntegral_add_eq s 0,zero_add] at b
  have z : 1 ≤ p.energy L := by
    apply le_of_mul_le_mul_right _ h.pos
    linarith only [h.toLoop.EL,l]
  have c := mul_le_mul (pow_le_pow_left₀ (by norm_num) (show 1/2≤U.u s by linarith) 3)
    z zero_le_one (by positivity)
  unfold Window.P at r
  unfold Jet.energy at c
  linarith only [b,c,r]

theorem short_off (h : Tiny δ) (d : Watch M w S (δ^4)) (ht : t∈Icc 0 S)
    (r : (M.track w).P t < 1/64) (l : M.L t<1) (s : ℝ) :
    (localize w δ).Off t s := by
  apply inactive
  by_contra! e
  exact (not_le.mpr l) (long_enough (d.win t ht) (pow_le_one₀ h.pos.le h.unit) r e)

end

/-! ## The integral cost of the normal force -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}

theorem length_factor (h : Valid p U L a) (s : ℝ) : U.φ s ≤ U.W s := by
  have k := h.unit s
  have i : U.Q s ≤ U.u s/2 := max_le (by linarith [k.2]) (by linarith [k.1])
  rcases le_or_gt (U.u s) (1/2) with e|e
  · rw [Window.φ,Window.Q,max_eq_right (by linarith : U.u s-1/2≤0),zero_pow (by decide : 2≠0)]
    exact (h.W_pos s).le
  have c := pow_le_pow_left₀ (show 0≤U.Q s from le_max_right _ _) i 2
  unfold Window.φ Window.W
  linarith only [c,mul_le_mul_of_nonneg_right e.le (sq_nonneg (U.u s)),sq_nonneg (U.u s)]

theorem rate_integral (h : Valid p U L a) (b : ℝ) :
    (∫ s in (0:ℝ)..L, rate p U b s)^2 ≤
      256*U.Z p L*(4*U.P p L+2*b^2*U.J L) := by
  let f (s) := U.u s^2*|p.F s|
  let g (s) := U.Q s*(|p.k s|+b)
  have cf : Continuous f := (h.cu.pow 2).mul p.cF.abs
  have cg : Continuous g := h.cQ.mul (p.ck.abs.add continuous_const)
  have l := h.pos.le
  have i : (∫ s in (0:ℝ)..L, f s^2) ≤ U.Z p L := by
    apply intervalIntegral.integral_mono_on l ((cf.pow 2).intervalIntegrable _ _)
      ((h.cW.mul (p.cF.pow 2)).intervalIntegrable _ _)
    intro s _
    dsimp only [f,Window.W,Pi.pow_apply,Pi.mul_apply]
    rw [mul_pow,sq_abs,←pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (h.u_pos s).le (h.unit s).2 (by decide : 3≤2*2)) (sq_nonneg _)
  have j : (∫ s in (0:ℝ)..L, g s^2) ≤ 4*U.P p L+2*b^2*U.J L := by
    have k := (h.cW.mul (p.ck.pow 2)).const_mul 2
    have r := h.cφ.const_mul (2*b^2)
    have z := intervalIntegral.integral_mono_on (μ:=volume) l ((cg.pow 2).intervalIntegrable _ _)
      ((k.add r).intervalIntegrable _ _) (by
        intro s _
        change g s^2 ≤ 2*(U.W s*p.k s^2)+2*b^2*U.φ s
        rw [show g s^2=U.φ s*(|p.k s|+b)^2 by unfold g Window.φ; rw [mul_pow]]
        have q : (|p.k s|+b)^2 ≤ 2*p.k s^2 + 2*b^2 := by
          nlinarith [sq_nonneg (|p.k s|-b),sq_abs (p.k s)]
        have t : 0≤U.φ s := sq_nonneg _
        linear_combination (U.φ s)*q + 2*(p.k s)^2 * length_factor h s)
    erw [intervalIntegral.integral_add (k.intervalIntegrable ..) (r.intervalIntegrable ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at z
    simp only [Pi.pow_apply,Pi.mul_apply] at z
    unfold Window.P Window.J
    linarith only [z]
  rw [show rate p U b=(fun s => 16*(f s*g s)) from funext fun _ => mul_assoc _ _ _,
    intervalIntegral.integral_const_mul,mul_pow]
  rw [show (16:ℝ)^2=256 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((int_mul_sq_le cf cg l).trans (mul_le_mul i j
    (intervalIntegral.integral_nonneg_of_forall l (fun _ => sq_nonneg _)) h.Z_nn)) (by norm_num)

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.root_power
#print axioms MigrationGeometry.Carrier.RelativeGraph.slope_power
#print axioms MigrationGeometry.Carrier.RelativeGraph.transported
#print axioms MigrationGeometry.Carrier.RelativeGraph.Tiny.margin
#print axioms MigrationGeometry.Carrier.RelativeGraph.Tiny.first
#print axioms MigrationGeometry.Carrier.RelativeGraph.Tiny.second
#print axioms MigrationGeometry.Carrier.RelativeGraph.rate_on
#print axioms MigrationGeometry.Carrier.RelativeGraph.chip_mass
#print axioms MigrationGeometry.Carrier.RelativeGraph.chip_stress
#print axioms MigrationGeometry.Carrier.RelativeGraph.Tiny.unit_slope
#print axioms MigrationGeometry.Carrier.RelativeGraph.Tiny.on_window
#print axioms MigrationGeometry.Carrier.RelativeGraph.long_enough
#print axioms MigrationGeometry.Carrier.RelativeGraph.short_off
#print axioms MigrationGeometry.Carrier.RelativeGraph.rate_integral
