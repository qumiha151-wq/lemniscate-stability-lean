import SolitonClassification.Remainders.QuarterExtension

/-! # The three model moments and endpoint displacement -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}
variable {a₀ : ℝ} {u₀ v₀ : ℝ → ℝ}

theorem short_arc (j : a₀≤b) (u : Continuous u₀) (v : Continuous v₀)
    (h : ∀ t ∈ Icc a₀ b, u₀ t≤v₀ t+K) :
    (∫ t in a₀..b, u₀ t)≤(∫ t in a₀..b, v₀ t)+K*(b-a₀) := by
  have m := v.intervalIntegrable a₀ b («μ» := volume)
  have k := intervalIntegrable_const (a:=a₀) (b:=b) («μ» := volume) (c:=K)
  have w := intervalIntegral.integral_mono_on j (u.intervalIntegrable ..) (m.add k) h
  rw [intervalIntegral.integral_add m k,intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a₀)] at w
  exact w

theorem input_gap (f : Stage p C) (h : x∈Icc (stopAngle p C) (π/2))
    (k : |axis p|≤y+158*C^2*μ p) (l : 0≤y) (m : n≤3) :
    amplitude (axis p) x^n≤y^n+2256*C^4*μ p := by
  have a := Excess.mesh_pos p
  have b := f.cp
  have u : amplitude (axis p) x≤y+188*C^2*μ p := by
    have q := mul_le_mul_of_nonneg_right (show C≤C^2 by nlinarith only [f.large]) a.le
    linarith only [ell_upper (axis p) x,upper_cosine f h,k,q]
  exact (power_loss m f.large (ell_nn ..) l (ell_bound f x) (by positivity) u).trans_eq (by ring)

namespace Span
variable (g : Span p C X)
include g

theorem tail (i : e^2=1) (m : 0<n) (l : n≤3) :
    (∫ x in stopAngle p C..π/2, amplitude (axis p) x^n) ≤
      (∫ x in stopAngle p C..X, (g.side i).r x^n)+135360*C^5*μ p^2 := by
  let b := 2256*C^4*μ p
  have v := Excess.mesh_pos p
  have w := g.cp
  have h : b*(π/2-stopAngle p C)≤135360*C^5*μ p^2 :=
    (mul_le_mul_of_nonneg_left (gap_angle g.toStage) (by unfold b;positivity)).trans_eq
      (by unfold b;ring)
  have a := (ell_cont (axis p)).pow n
  rcases g.full with rfl|k
  · refine (short_arc g.angle_lt.le a ((g.side i).r_c.pow n) (K:=b) ?_).trans
      (add_le_add le_rfl h)
    intro x j
    apply input_gap g.toStage j _ ((g.side i).r_nn _) l
    linarith only [g.major i g.stop j (g.live i),show 0<C^2*μ p by positivity]
  have u := intervalIntegral.integral_nonneg («μ» := volume) g.start
    (f:=fun x => (g.side i).r x^n) (fun x _ => pow_nonneg ((g.side i).r_nn x) _)
  have z : ∀ x∈Icc (stopAngle p C) (π/2), amplitude (axis p) x^n≤(0:ℝ)+b := by
    intro x j
    have r := input_gap g.toStage j (y:=0) (by simpa using k) le_rfl l
    rwa [zero_pow m.ne'] at r
  have y := short_arc g.angle_lt.le a (continuous_const (y:=(0:ℝ))) z
  rw [intervalIntegral.integral_zero,zero_add] at y
  exact (y.trans h).trans (le_add_of_nonneg_left u)

theorem moments (m : 0<n) (l : n≤3) :
    2*ideal (axis p) n (π/2)≤actual (g.side p₁) n X+actual (g.side m₁) n X+
      274008*C^5*μ p^2 := by
  have r := middle g.toStage l
  have a := g.tail p₁ m l
  have b := g.tail m₁ m l
  have h (F : ℝ → ℝ) (u : Continuous F) (x : ℝ) :
      (∫ t in (0:ℝ)..x,F t)=(∫ t in (0:ℝ)..stopAngle p C,F t)+
      ∫ t in stopAngle p C..x,F t :=
    (intervalIntegral.integral_add_adjacent_intervals (u.intervalIntegrable ..)
      (u.intervalIntegrable ..)).symm
  unfold ideal actual at *
  dsimp only at r
  rw [h (fun t => amplitude (axis p) t^n) ((ell_cont _).pow _) (π/2),
    h (fun t => (g.side p₁).r t^n) ((g.side p₁).r_c.pow _) X,
    h (fun t => (g.side m₁).r t^n) ((g.side m₁).r_c.pow _) X]
  linarith only [a,b,r]
end Span

end

/-! ## A real bound on the terminal momentum -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}
theorem upper_velocity (f : Stage p C) (i : e^2=1) :
    |((f.side i).V (stopAngle p C)).re|≤42*C*μ p := by
  let d := f.side i
  let x := stopAngle p C
  have v : ‖d.V x-vel0 (d.U 0) x‖≤5*C*μ p :=
    (f.basic i f.angle_lt f.stop_cos.ge f.angle_pos (right_mem_Icc.mpr f.angle_pos.le)).1
  have h := (Complex.abs_re_le_norm _).trans v
  rw [Complex.sub_re,vel0_re,abs_le] at h
  have a : |(d.U 0).re *sin x|≤7*C*μ p := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (f.real_side i)
  have b : cos x=30*C*μ p := f.stop_cos
  change |(d.V x).re|≤_
  rw [abs_le] at a ⊢
  constructor <;> linarith only [h,a,b,show 0≤C*μ p from mul_nonneg f.cp.le (Excess.mesh_pos p).le]

namespace Span
variable (g : Span p C X)
include g

theorem pos : 0<X := g.angle_pos.trans_le g.start

theorem cap_velocity (i : e^2=1) (j : x∈Icc (stopAngle p C) X) :
    |((g.side i).V x).re|≤164*C^2*μ p := by
  obtain ⟨φ,l⟩ := (g.live i).clock g.pos
  have u := g.movement i l g.stop j
  dsimp only at u
  have a := (Complex.abs_re_le_norm _).trans u
  rw [Complex.sub_re] at a
  have k := upper_velocity g.toStage i
  have v := mul_le_mul_of_nonneg_right (show C≤C^2 by nlinarith only [g.large])
    (Excess.mesh_pos p).le
  rw [abs_le] at a k ⊢
  constructor <;> linarith only [v,a,k]

theorem cap_change (i : e^2=1) :
    |((g.side i).U X).re-((g.side i).U (stopAngle p C)).re|≤9902*C^3*μ p^2 := by
  obtain ⟨φ,l⟩ := (g.live i).clock g.pos
  let d := g.side i
  let t := stopAngle p C
  let w := fun x => (d.U x-d.CU φ x).re
  have v := Excess.mesh_pos p
  have c := g.cp
  have j {x} (h : x∈Icc t X) : x∈Icc 0 X := ⟨g.angle_pos.le.trans h.1,h.2⟩
  have k : ∀ x∈Icc t X, ∃ y, HasDerivAt w y x ∧ ‖y‖≤165*C^2*μ p := by
    intro x h
    refine ⟨(d.V x-d.RU φ x).re,Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (l.adjusted_U (j h)),?_⟩
    rw [Real.norm_eq_abs,Complex.sub_re]
    have b : |(d.RU φ x).re|≤C*μ p :=
      (Complex.abs_re_le_norm _).trans (g.factors i l (j h)).2.2.1
    refine (abs_sub ..).trans ((add_le_add (g.cap_velocity i h) b).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (show C≤C^2 by nlinarith only [g.large]) v.le]
  have o := rise g.start k
  rw [Real.norm_eq_abs] at o
  have s : |w X-w t|≤9900*C^3*μ p^2 :=
    o.trans ((mul_le_mul_of_nonneg_left (small_width g.toStage g.stop) (by positivity :
      0≤165*C^2*μ p)).trans_eq (by ring))
  have a (x : ℝ) (h : x∈Icc t X) : |(d.CU φ x).re|≤C*μ p^2 :=
    (Complex.abs_re_le_norm _).trans (g.factors i l (j h)).1
  have A := a X (right_mem_Icc.mpr g.start)
  have B := a t (left_mem_Icc.mpr g.start)
  have q : C≤C^3 := by simpa using pow_le_pow_right₀ g.large (by decide : 1≤3)
  change |(d.U X).re-(d.U t).re|≤_
  simp only [w,Complex.sub_re,abs_le] at s A B ⊢
  constructor <;> linarith only [s,A,B,mul_le_mul_of_nonneg_right q (sq_nonneg (μ p))]
end Span

end

/-! ## Displacement of the two ends of the comparison arc -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}
namespace Span
variable (g : Span p C X)
include g

theorem width :
    2-21878*C^3*μ p^2≤((g.side p₁).U X).re+((g.side m₁).U X).re := by
  have a := projection g.toStage (right_mem_Icc.mpr g.angle_pos.le)
  have w := sin_gap g.angle_pos.le g.angle_lt
  rw [g.stop_cos] at w
  have t := mul_le_mul_of_nonneg_right (show C^2≤C^3 from
    pow_le_pow_right₀ g.large (by decide)) (sq_nonneg (μ p))
  linarith only [a,w,t,(abs_le.mp (g.cap_change p₁)).1,(abs_le.mp (g.cap_change m₁)).1]

theorem actual_position (i : e^2=1) :
    (D:ℂ)*(g.side i).U X=(e:ℂ)*p.slow.Y (e*(g.side i).time X)*Peak.base p := by
  rw [Dial.U,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr D_pos.ne')]
  rfl

theorem displacement :
    D*(2-21878*C^3*μ p^2)≤dist (p.slow.Y ((g.side p₁).time X))
      (p.slow.Y (-(g.side m₁).time X)) := by
  have a := g.actual_position p₁
  have b := g.actual_position m₁
  rw [Complex.ofReal_one,one_mul,one_mul] at a
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,neg_one_mul] at b
  have m := mul_le_mul_of_nonneg_left g.width D_pos.le
  rw [dist_eq_norm_sub,show ‖p.slow.Y ((g.side p₁).time X) - p.slow.Y (-(g.side m₁).time X)‖ =
    ‖p.slow.Y ((g.side p₁).time X) - p.slow.Y (-(g.side m₁).time X)‖ * ‖Peak.base p‖ by rw [Peak.base_norm,mul_one],←norm_mul,sub_mul]
  rw [neg_mul] at b
  rw [←a,sub_eq_add_neg (_ : ℂ),←b,←mul_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos D_pos]
  rw [←Complex.add_re] at m
  exact m.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) D_pos.le)
end Span

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.Span.tail
#print axioms ClosedSimilarity.Limits.Remainders.Span.moments
#print axioms ClosedSimilarity.Limits.Remainders.Span.cap_velocity
#print axioms ClosedSimilarity.Limits.Remainders.Span.cap_change
#print axioms ClosedSimilarity.Limits.Remainders.Span.displacement
