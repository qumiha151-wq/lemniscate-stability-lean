import SolitonClassification.Remainders.ClosedBending
import SolitonClassification.Limits.HighCount

/-! # The weighted phase error over the entire comparison arc -/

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
variable {z : Motion} {Z : Set ℝ} {α : ℝ}

theorem clock_weight (w : StressWindow z C α) (l : α≤r) (a : r^2=z.w t) :
    |(2*α^3*z.clock t-z.r t)*r|≤C*α^2 := by
  have h := w.pos
  have q := h.trans_le l
  have j : 0<z.w t := a ▸ sq_pos_of_pos q
  have f : |z.m t| * |z.F t|≤C :=
    (mul_le_of_le_one_left (abs_nonneg _) (z.m_bound j)).trans (w.force t)
  rw [Motion.clock,show 2*α^3*(z.h*z.r t/2-z.m t*z.F t/(2*z.w t))-z.r t =
    -(α^3*(z.m t*z.F t)/z.w t) by
      rw [mul_sub,show 2*α^3*(z.h*z.r t/2)=z.r t by linear_combination z.r t*w.eq]
      field_simp
      ring,←a,neg_mul,abs_neg,show α^3*(z.m t*z.F t)/r^2*r=α^3*(z.m t*z.F t)/r by
        field_simp]
  rw [abs_div,abs_of_pos q,abs_mul,abs_of_pos (by positivity : 0<α^3),
    abs_mul,div_le_iff₀ q]
  have c := w.Cpos
  exact (mul_le_mul_of_nonneg_left f (by positivity : 0≤α^3)).trans
    (by rw [show α^3*C=C*α^2*α by ring];gcongr)

theorem count_clock (w : StressWindow z C α) (r : RootChoice z Z)
    (l : s<t) (h : ∀ x∈Icc s t, C*α^2≤z.w x) :
    ∃ φ : ℝ → ℝ, (∀ x∈Icc s t, HasDerivAt φ (z.clock x) x) ∧
      2*(φ t-φ s)≤cycle*(((Ico s t ∩ Z).ncard:ℝ)+1) := by
  obtain ⟨g,m⟩ := z.lift l (fun x i => (w.high (h x i)).1)
  have j := cycle_pos
  have v : 0<cycle/2 := by positivity
  let f (x : ℝ) := g x/(cycle/2)
  have d (x : ℝ) (i : x∈Icc s t) : HasDerivAt f (z.clock x/(cycle/2)) x :=
    (m x i).1.div_const _
  have c : ContinuousOn f (Icc s t) := fun x i => (d x i).continuousAt.continuousWithinAt
  have b : StrictMonoOn f (Icc s t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) c ?_
    intro x i
    have k := interior_subset i
    rw [(d x k).deriv]
    exact div_pos (w.clock_positive (h x k)) v
  have e (x : ℝ) (i : x∈Icc s t) : x∈Z ↔ ∃ n : ℤ, f x=n := by
    have a := (w.high (h x i)).1
    have y : z.K x=0 ↔ M (g x)=0 := by
      rw [(m x i).2.1,Motion.m,div_eq_zero_iff,or_iff_left (z.r_pos a).ne']
    simp only [r.strong a,y,M_zero_iff,f,div_eq_iff v.ne']
  have k := (abs_le.mp (count_lattice l.le c b e).2).1
  refine ⟨g,fun x i => (m x i).1,?_⟩
  unfold f at k
  rw [←sub_div] at k
  have u := (div_le_iff₀ v).mp (show (g t-g s)/(cycle/2)≤((Ico s t ∩ Z).ncard:ℝ)+1 by
    linarith only [k])
  linarith only [u]

end

/-! ## A single stress floor on the entire comparison arc -/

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
namespace Lap
variable (g : Lap p C X)
include g

theorem time_mem (i : e^2=1) (j : x∈Icc 0 X) :
    e*(g.side i).time x ∈ Icc g.backTime g.outTime := by
  have m := (g.side i).time.monotone
  have a : 0≤(g.side i).time x := ((g.side i).time_zero.symm.le.trans (m j.1))
  have b := m j.2
  rcases sq_eq_one_iff.mp i with rfl|rfl
  · rw [one_mul]
    exact ⟨g.order.1.le.trans a,b⟩
  rw [neg_one_mul]
  exact ⟨neg_le_neg b,(neg_nonpos.mpr a).trans g.order.2.le⟩

theorem threshold (k : Profile.universal≤C)
    (j : t ∈ Icc g.backTime g.outTime) : Profile.universal*μ p^2≤p.slow.w t := by
  have h {e : ℝ} (i : e^2=1) {x : ℝ} (a : x∈Icc 0 ((g.side i).time X)) :
      Profile.universal*μ p^2≤p.slow.w (e*x) := by
    let d := g.side i
    have w : d.time.symm x ∈ Icc 0 X := by
      rw [mem_Icc,d.time.le_symm_apply,d.time.symm_apply_le,d.time_zero]
      exact a
    have c := g.cp
    have u := Excess.mesh_pos p
    have v := pow_le_pow_left₀ (by positivity : 0≤C*μ p) (g.live i _ w) 2
    rw [Dial.r_sq,OrderIso.apply_symm_apply,mul_pow] at v
    exact (mul_le_mul_of_nonneg_right (k.trans (by nlinarith only [g.large] : C≤C^2))
      (sq_nonneg (μ p))).trans (v.trans_eq (Peak.size p i x))
  rcases le_total 0 t with a|a
  · simpa only [one_mul] using h p₁ (x:=t) ⟨a,j.2⟩
  simpa using h m₁ (x:= -t) ⟨neg_nonneg.mpr a,neg_le.mp j.1⟩

end Lap

end

/-! ## Transport the lift in both directions -/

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
namespace Lap
variable (g : Lap p C X)
include g

theorem clock_step (i : e^2=1) (j : x∈Icc 0 X) :
    |2*μ p^3*p.slow.clock (e*(g.side i).time x)*(g.side i).r x-
      √2*(g.side i).r x^2|≤Profile.universal*μ p^2 := by
  let d := g.side i
  have w := p.windowData g.high
  rw [scale_eq] at w
  have m : d.r x^2=p.slow.w (e*d.time x) :=
    (d.r_sq _).trans (Peak.size p i _)
  have h : μ p≤d.r x := (g.live i).active j
  have u := clock_weight w h m
  have a : p.slow.r (e*d.time x)=√2*d.r x := by
    rw [Motion.r,←m,Real.sqrt_mul (by norm_num),Real.sqrt_sq (d.r_nn x)]
  rw [a,sub_mul,mul_assoc (√2),←sq] at u
  exact u

theorem phase_integral (i : e^2=1)
    (l : ∀ y∈Icc g.backTime g.outTime, HasDerivAt φ (p.slow.clock y) y) :
    √2*actual (g.side i) 2 X≤
      2*μ p^3*omega0*(e*φ (e*(g.side i).time X)-e*φ 0)+
        Profile.universal*μ p^2*(π/2) := by
  let d := g.side i
  let F (x : ℝ) := (2*μ p^3*omega0*e)*φ (e*d.time x)-√2*actual d 2 x
  have v : increment F 0 X (Profile.universal*μ p^2*(X-0)) := by
    apply derivative_increment g.pos.le
    intro x j
    refine ⟨_,?_,g.clock_step i j⟩
    have b := d.r_c.pow 2
    have a : HasDerivAt (actual d 2) (d.r x^2) x :=
      intervalIntegral.integral_hasDerivAt_right (b.intervalIntegrable 0 x)
        (b.stronglyMeasurableAtFilter ..) b.continuousAt
    have k := (l _ (g.time_mem i j)).comp x
      ((Dial.dtime ((g.live i).active j)).const_mul e)
    apply ((k.const_mul (2*μ p^3*omega0*e)).sub (a.const_mul (√2))).congr_deriv
    dsimp [d]
    rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,div_eq_mul_inv]
    have a₁ := mul_inv_cancel₀ omega0_pos.ne'
    linear_combination 2*μ p^3*p.slow.clock (e*(g.side i).time x)*(g.side i).r x*
      (e^2*a₁+i)
  have m := (abs_le.mp v).1
  have z : actual d 2 0=0 := by simp [actual]
  simp only [F,d.time_zero,mul_zero,z,sub_zero] at m
  have q := mul_le_mul_of_nonneg_left g.stop
    (mul_nonneg (zero_le_one.trans Profile.universal_large) (sq_nonneg (μ p)))
  unfold d at m
  linarith only [m,q]
end Lap

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.clock_weight
#print axioms ClosedSimilarity.Limits.Remainders.count_clock
#print axioms ClosedSimilarity.Limits.Remainders.Lap.threshold
#print axioms ClosedSimilarity.Limits.Remainders.Lap.clock_step
#print axioms ClosedSimilarity.Limits.Remainders.Lap.phase_integral
