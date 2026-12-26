import SolitonClassification.Excess.CutPlacement

/-! # Attainment by rotating waves in the unit-dilation normalization -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral
variable {a b L A q K s t r R B C m c : ℝ} {u : PeriodicSupportProfile a b L}
variable {w : Arc L A q K} {z : ℕ → Arc L A q K}

variable {d : Family L A q K a b} {n : ℕ}
namespace Departure

variable (h : Trip L A q K a b n)

variable {J M : ℝ}

theorem radial_scale {p : Profile} (l : 0<R) (j : 1≤J) (u : p.A≤J*R^3) :
    1/R≤J*(p.A*mesh p^2) := by
  have a := p.Ap
  have b := raise_pos p
  have v := zero_lt_one.trans_le j
  have k : p.A≤J^3*R^3 :=
    u.trans (mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_right₀ j (by decide : 1≤3)) (by positivity))
  have q : (raise p^2)^3≤(J*p.A*R)^3 := by
    rw [show (raise p^2)^3=(raise p^3)^2 by ring,raise_cube]
    linarith only [mul_le_mul_of_nonneg_right k (by positivity : 0≤p.A^3)]
  have t := le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity : 0≤J*p.A*R) q
  rw [mesh]
  field_simp
  linarith only [t]

theorem stress_scale {p : Profile} (l : 0<R) (u : p.A≤J*R^3) :
    raise p/R^3≤J*(p.A*mesh p^2) := by
  have a := p.Ap
  have b := mesh_pos p
  rw [←mesh_stress,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0≤p.A*mesh p^2)]

def price (C B M J : ℝ) := 2500*D*C^3+M*J+2*B*(43*C)^2*J

theorem half_cost
    (v : 0<B) (k : Corridor h.arc B Ray.rightTime)
    (j : 1≤J) (u : h.profile.A≤J*h.arc.R^3)
    (g : 0≤M) (f : deficit h.arc (h.arc.R^3) ≤ M/h.arc.R)
    (i : s≤h.duration) (c : Cut h.profile C s) :
    s≤h.profile.A*D+price C B M J*(h.profile.A*mesh h.profile^2) := by
  have r := h.arc.pos
  have m := mul_le_mul_of_nonneg_left (radial_scale r j u) g
  rw [←mul_div_assoc,mul_one] at m
  have a := mul_le_mul_of_nonneg_left (stress_scale r u) (sq_nonneg (43*C))
  rw [←mul_div_assoc] at a
  have b := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right c.height (pow_nonneg r.le 3)).trans a) v.le
  rw [←mul_div_assoc] at b
  unfold price
  linarith only [radial_extension h v k i,f.trans m,b,c.distance]

end Departure

end

/-! ## The arc containing the maximum straddles the half-period -/

section

open Spiral
variable {a b L A q K s t r R B C m c : ℝ} {u : PeriodicSupportProfile a b L}
variable {w : Arc L A q K} {z : ℕ → Arc L A q K}

variable {d : Family L A q K a b} {n : ℕ}
namespace Departure

variable (h : Trip L A q K a b n)

variable {J M : ℝ}

theorem outside_cost
    (v : 0<B) (k : Corridor h.arc B Ray.rightTime)
    (j : 1≤J) (u : h.profile.A≤J*h.arc.R^3)
    (g : 0≤M) (f : deficit h.arc (h.arc.R^3) ≤ M/h.arc.R)
    (l : A<raise h.profile) (c : Narrow h.profile C)
    (y : h.profile.length<2*spanTime h.profile C) :
    h.profile.length-spanTime h.profile C≤2*D+2*price C B M J*mesh h.profile^2 := by
  obtain ⟨s,t,i,o,r,z,w⟩ := c.placement ((center_low h).trans_lt l)
  have a := h.profile.Ap
  rw [Profile.length,div_lt_iff₀ a,h.period] at y
  rw [h.period] at o
  have m : s≤h.duration := by linarith only [r,o,y]
  have e : h.profile.c.period-t≤h.duration := by
    rw [h.period]
    linarith only [r,i,y]
  have x := half_cost h v k j u g f m z
  have b := half_cost h v k j u g f e (mirror_cut h w)
  rw [Profile.length,sub_le_iff_le_add,div_le_iff₀ a]
  linarith only [r,x,b]

theorem length_identity : Ray.diameterLength=minLength := by
  rw [Ray.diameterLength,←D_sq,Real.sqrt_sq D_pos.le,minLength,halfTime,D,←freq]
  have a := omega0_pos
  field_simp
  ring

theorem critical (d : Family L A q K a b) : Critical d.profile :=
  ⟨d.large_A,by rw [←length_identity];exact d.length_limit⟩

theorem more_than_half (d : Family L A q K a b)
    (c : ∀ᶠ n in atTop, Narrow (d.profile n) C) :
    ∀ᶠ n in atTop, (d.profile n).length<2*spanTime (d.profile n) C := by
  have g := critical d
  have m := (g.span_leading c).const_mul 2
  have e : 0<2*(2*halfTime)-minLength := by linarith only [length_gap]
  exact ((m.sub g.leading).eventually (lt_mem_nhds e)).mono (fun _ y => sub_pos.mp y)

end Departure

end

/-! ## Attainment of the logarithmic bound by the two-sided radial wave -/

section

open Spiral
variable {a b L A q K s t r R B C m c : ℝ} {u : PeriodicSupportProfile a b L}
variable {w : Arc L A q K} {z : ℕ → Arc L A q K}

variable {d : Family L A q K a b} {n : ℕ}
namespace Departure

theorem common_bound (d : Family L A q K a b)
    (c : ∀ᶠ n in atTop, Narrow (d.profile n) C) :
    ∃ T : ℝ, ∀ᶠ n in atTop,
      (d.profile n).length-spanTime (d.profile n) C≤2*D+T*mesh (d.profile n)^2 := by
  obtain ⟨p,g,_⟩ := d.inlet
  obtain ⟨Q,l,k⟩ := (d.far g).corridor Ray.right_pos Ray.right_end
  obtain ⟨M,e,f⟩ := radial_chord d
  let J := 1+1/√(3*γ)
  have j : 1≤J := le_add_of_nonneg_right (by positivity)
  have i := d.amplitude.eventually_lt_const (show 1/√(3*γ)<J by unfold J;linarith)
  have a : Tendsto (fun n => raise (d.profile n)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp d.large_A
  refine ⟨2*price C Q M J,?_⟩
  filter_upwards [k,f,c,more_than_half d c,i,a.eventually (eventually_gt_atTop A)]
    with n y z v h t m
  have u := (div_lt_iff₀ (pow_pos (d.arc n).pos 3)).mp t
  exact outside_cost (d.trip n) l y j u.le e z m v h

theorem negligible_loss (d : Family L A q K a b)
    (c : ∀ᶠ n in atTop, Narrow (d.profile n) C) :
    Tendsto (fun n => loss (d.profile n) C/gauge (d.profile n)) atTop (𝓝 0) := by
  obtain ⟨T,u⟩ := common_bound d c
  have g := critical d
  have k := (mesh_negligible g.high).const_mul (T+2600*D*C^3)
  rw [mul_zero] at k
  have j := d.large_A.eventually (eventually_gt_atTop (1:ℝ))
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards [j,g.fits c] with n l i
    exact div_nonneg (loss_nonneg i.le) (gauge_pos l).le
  filter_upwards [c,j,u] with n f l b
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (gauge_pos l).le
  unfold loss
  linarith only [b,f.chord_projection]

theorem sharp (d : Family L A q K a b) :
    Tendsto (fun n => ratio (d.profile n)) atTop (𝓝 logCoefficient) := by
  obtain ⟨C,c⟩ := (critical d).narrow.exists
  exact ((critical d).attainment c).mpr (negligible_loss d c)

theorem rotating_length (d : Family L A q K a b) :
    Tendsto (fun n => ((d.profile n).c.period-minLength*(d.profile n).A)*
      (d.profile n).A^((1:ℝ)/3)/log (d.profile n).A) atTop (𝓝 (2*cStar^2/(3*omega0))) :=
  (sharp d).congr (fun _ => ratio_eq _)

end Departure

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Departure.half_cost
#print axioms ClosedSimilarity.Limits.Excess.Departure.outside_cost
#print axioms ClosedSimilarity.Limits.Excess.Departure.critical
#print axioms ClosedSimilarity.Limits.Excess.Departure.more_than_half
#print axioms ClosedSimilarity.Limits.Excess.Departure.negligible_loss
#print axioms ClosedSimilarity.Limits.Excess.Departure.sharp
#print axioms ClosedSimilarity.Limits.Excess.Departure.rotating_length
