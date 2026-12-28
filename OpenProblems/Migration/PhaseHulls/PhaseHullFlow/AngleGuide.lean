import PhaseHullFlow.LocalAverages

/-! # A moving angular reference with a controlled slope and time change -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem mean_jump (med : Medium P α Λ A) (j : Step P δ A f g q)
    (k : variation P g≤K) (e : 0<h) (u : 0<r) (b : ∀ x∈Icc (0:ℝ) P,r≤massAt P h x)
    (i : x∈Icc 0 P) : |average P h g x-average P h f x|≤δ*(Λ*K/r) := by
  have p := med.per
  have w := tent_lip P h x
  have y : AbsolutelyContinuousOnInterval (tent P h x) 0 P :=
    w.lipschitzOnWith.absolutelyContinuousOnInterval
  have z : (∫ s in 0..P,tent P h x s*g s)-(∫ s in 0..P,tent P h x s*f s)
      = δ*(∫ s in 0..P,tent P h x s*deriv q s) := by
    rw [←intervalIntegral.integral_sub (tent_int j.new h x) (tent_int j.old h x),
      ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [j.flow] with s l a
    rw [←mul_sub,←l a,mul_left_comm]
  have t : tent P h x P=tent P h x 0 := by simp [tent,min_eq_left p.le,min_eq_right p.le]
  have l : |∫ s in 0..P,deriv (tent P h x) s*q s|≤Λ*K := by
    refine (intervalIntegral.abs_integral_le_integral_abs p.le).trans
      (le_trans ?_ ((med.flux_bound j).trans (mul_le_mul_of_nonneg_left k
        ((med.nz i).le.trans (med.band x i).2))))
    apply intervalIntegral.integral_mono_on p.le
      (y.intervalIntegrable_deriv.mul_continuousOn j.flux.continuousOn).abs
      j.flux.continuousOn.abs.intervalIntegrable
    intro s _
    rw [abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    simpa using norm_deriv_le_of_lipschitz (x₀:=s) w
  have m := j.time
  apply le_of_mul_le_mul_right _ u
  refine (mul_le_mul_of_nonneg_left (b x i) (abs_nonneg _)).trans ?_
  rw [average,average,←sub_div,abs_div,abs_of_pos (massAt_pos p e i),
    div_mul_cancel₀ _ (massAt_pos p e i).ne',z,y.integral_mul_deriv_eq_deriv_mul j.flux,
    t,j.loop,sub_self,zero_sub,abs_mul,abs_neg,abs_of_pos m,mul_assoc δ,
    div_mul_cancel₀ _ u.ne']
  exact mul_le_mul_of_nonneg_left l m.le
end Angular

end

/-! ## Correction of the endpoint increment -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def defect (P h : ℝ) (f : ℝ → ℝ) :=
  f P-f 0-(average P h f P-average P h f 0)

def smooth (P h : ℝ) (f : ℝ → ℝ) := fun x => average P h f x+(x/P)*defect P h f

theorem increment (p : 0<P) (f : ℝ → ℝ) (h : ℝ) :
    smooth P h f P-smooth P h f 0=f P-f 0 := by
  unfold smooth defect
  rw [div_self p.ne',zero_div];ring

theorem defect_le (p : 0<P) (e : 0<h) (v : AC2 P f) (w : Osc P h L f) :
    |defect P h f|≤2*L := by
  have a := abs_le.mp (mean_close p e (left_mem_Icc.mpr p.le) v w)
  have b := abs_le.mp (mean_close p e (right_mem_Icc.mpr p.le) v w)
  unfold defect
  rw [abs_le];constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem shift_bound (p : 0<P) (i : x∈Icc 0 P) (u : |a|≤d) : |x/P*a|≤d := by
  have l : |x/P|≤1 := by rw [abs_of_nonneg (div_nonneg i.1 p.le)];exact (div_le_one p).mpr i.2
  rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) l).trans u

theorem smooth_close (p : 0<P) (e : 0<h) (v : AC2 P f) (w : Osc P h L f)
    (i : x∈Icc 0 P) : |f x-smooth P h f x|≤3*L := by
  rw [abs_sub_comm,smooth,add_sub_right_comm]
  linarith only [(abs_add_le _ _).trans
    (add_le_add (mean_close p e i v w) (shift_bound p i (defect_le p e v w)))]

theorem smooth_lip (p : 0<P) (e : 0<h) (u : 0<r) (b : ∀ x∈Icc (0:ℝ) P,r≤massAt P h x)
    (v : AC2 P f) (k : variation P f≤K) (w : Osc P h L f)
    (i : x∈Icc 0 P) (j : y∈Icc 0 P) :
    |smooth P h f x-smooth P h f y|≤((K+L)*P/r+2*L/P)*|x-y| := by
  rw [smooth,smooth,add_sub_add_comm,←sub_mul,←sub_div,add_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add (mean_lip p e u b v k w i j) ?_
  rw [abs_mul,abs_div,abs_of_pos p]
  exact (mul_le_mul_of_nonneg_left (defect_le p e v w) (by positivity : 0≤|x-y|/P)).trans_eq
    (by ring)
end Angular

end

/-! ## Bounded spatial derivative and first-order time change -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

structure Guide (P R : ℝ) (f F : ℝ → ℝ) : Prop where
  reg : AbsolutelyContinuousOnInterval F 0 P
  close : ∀ x∈Icc (0:ℝ) P,|f x-F x|≤1/100
  same : f P-F P=f 0-F 0
  slope : ∀ᵐ x,x∈uIoc 0 P → |deriv F x|≤R

theorem guide (p : 0<P) (e : 0<h) (u : 0<r) (b : ∀ x∈Icc (0:ℝ) P,r≤massAt P h x)
    (v : AC2 P f) (k : variation P f≤K) (w : Osc P h (1/300) f)
    (y : (K+1/300)*P/r+2*(1/300)/P≤R) :
    Guide P R f (smooth P h f) := by
  have m := (variation_nonneg p f).trans k
  have z : 0≤R := le_trans (by positivity) y
  have t : LipschitzOnWith ⟨R,z⟩ (smooth P h f) (Icc 0 P) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a i c j
    rw [Real.dist_eq,Real.dist_eq]
    exact (smooth_lip p e u b v k w i j).trans (mul_le_mul_of_nonneg_right y (abs_nonneg _))
  refine ⟨(show LipschitzOnWith ⟨R,z⟩ (smooth P h f) (uIcc 0 P) by rwa [uIcc_of_le p.le])
      |>.absolutelyContinuousOnInterval,fun x i => (smooth_close p e v w i).trans (by norm_num),
    by linarith only [increment p f h],?_⟩
  have a : ∀ᵐ x : ℝ,x≠P := by simp [ae_iff]
  filter_upwards [a] with x i j
  rw [uIoc_of_le p.le] at j
  rw [←Real.norm_eq_abs]
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds j.1 (lt_of_le_of_ne j.2 i)) t

theorem smooth_jump (med : Medium P α Λ A) (j : Step P δ A f g q)
    (k : variation P g≤K) (e : 0<h) (u : 0<r) (b : ∀ x∈Icc (0:ℝ) P,r≤massAt P h x)
    (i : x∈Icc 0 P) : |smooth P h g x-smooth P h f x|≤δ*(3*(Λ*K/r)) := by
  have p := med.per
  have w := fun {x} (a : x∈Icc 0 P) => mean_jump med j k e u b a
  have a := abs_le.mp (w (left_mem_Icc.mpr p.le))
  have d := abs_le.mp (w (right_mem_Icc.mpr p.le))
  have l : |defect P h g-defect P h f|≤2*(δ*(Λ*K/r)) := by
    unfold defect;rw [j.seam,abs_le];constructor <;> linarith only [a.1,a.2,d.1,d.2]
  rw [smooth,smooth,add_sub_add_comm,←mul_sub]
  linarith only [(abs_add_le _ _).trans (add_le_add (w i) (shift_bound p i l))]
end Angular

end

/-! ## Uniform choice of scale and constants for comparison tests -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

structure Charts (P h K Λ R : ℝ) : Prop where
  pos : 0<R
  scale : 0<h
  good : ∀ {f},AC2 P f → variation P f≤K → Osc P h (1/300) f → Guide P R f (smooth P h f)
  time : ∀ {α A δ f g q},Medium P α Λ A → Step P δ A f g q → variation P g≤K →
    ∀ x∈Icc (0:ℝ) P,|smooth P h g x-smooth P h f x|≤δ*R

theorem charts (p : 0<P) (e : 0<h) (K Λ : ℝ) : ∃ R,Charts P h K Λ R := by
  obtain ⟨r,u,b⟩ := cutoff p e
  let R := max 1 (max ((K+1/300)*P/r+2*(1/300)/P) (3*(Λ*K/r)))
  refine ⟨R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),e,fun v k w =>
    guide p e u b v k w ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro α A δ f g q med j k x i
  exact (smooth_jump med j k e u b i).trans (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (le_max_right _ _)) j.time.le)

theorem small_scale (p : 0<P) (l : 0<γ) (y : 0<ν) (i : 0<C) (m : 0<T) :
    ∃ h>0,h≤1 ∧ ∀ {b s K ε t f},Envelope P γ ν b s C K ε t f →
      b≤h^2 → s≤T → 0≤t → 0<ε → ε≤1 → Osc P h (1/300) f := by
  let h := reach P (exp γ*(C+T)*300) ν
  obtain ⟨w,a,_,r⟩ := reach_bounds p (show 0<exp γ*(C+T)*300 by positivity) y
  have e : h≤1 := a.trans (by norm_num)
  refine ⟨h,w,e,?_⟩
  intro b s K ε t f v g₀ d t₁ o u x j z k q
  refine (v.osc p l w e g₀ t₁ d o x j z k q).trans ?_
  have c := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left m.le u)
    (show 0≤exp γ*h^(2*ν) by have : 0<h := w;positivity)
  change h^(2*ν)*(exp γ*(C+T)*300)≤1 at r
  linarith only [r,c]
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.mean_jump
#print axioms MigrationGeometry.PhaseHulls.Angular.smooth_lip
#print axioms MigrationGeometry.PhaseHulls.Angular.guide
#print axioms MigrationGeometry.PhaseHulls.Angular.smooth_jump
#print axioms MigrationGeometry.PhaseHulls.Angular.charts
#print axioms MigrationGeometry.PhaseHulls.Angular.small_scale
