import Migration.Carrier.ChartRecovery.PhysicalCoordinates

/-! # Pointwise identities for the original forcing at all angles -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ChartRecovery

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

namespace AtPoint
variable (e : AtPoint p J κ N m t q u)
include e

theorem root_ratio : p.rootRatio N m t q=2/(u.D+1) := by
  change 1+((1+(1/2:ℝ)*scalarRoot p.b N m t q)⁻¹-1)=_
  rw [add_sub_cancel,e.pulse_root,show (1:ℝ)+1/2*(u.D-1)=(u.D+1)/2 by ring,inv_div]

theorem weighted_root : p.rootRatio N m t q*u.b=u.D-1 := by
  rw [e.root_ratio]
  have z : 0<u.D+1 := by linarith [e.root]
  field_simp
  linarith [e.power]

theorem origin_height : p.startHeight N m t q=u.originG := by
  change 2 * (cos q*p.cut N m t q*(p.mask N m t q*p.L N m t q*p.bw N m t q) -
    p.mask N m t q*p.Lq N m t q*p.bw N m t q) - p.ew N m t q = _
  rw [e.cosine,e.L,e.Lq,e.bw,e.ew,Site.originG,← e.cut_eq]
  have i := e.exp
  field_simp
  linear_combination (2*u.c*p.cut N m t q*u.L-2*u.Lq)*e.mask_b

theorem origin_end : p.endMass J κ N m t q =
    (2*u.Z*(u.L-u.Z)+(u.L-u.Z)^2)/u.ε/spanR u := by
  change 2*(p.Z N m t q*((width J κ N m t q)⁻¹*p.endw N m t q)) +
    (width J κ N m t q)⁻¹*(p.L N m t q-p.Z N m t q)*p.endw N m t q=_
  rw [e.Z,e.L,e.endw,e.width_eq]; ring

theorem origin_center : p.mask N m t q*p.centerMass N m t q =
    (2*u.D*u.z*u.L + (u.D-1)*u.L^2-u.P)/u.ε := by
  change p.mask N m t q * (2*((1+scalarRoot p.b N m t q)*
    (p.mask N m t q*p.L N m t q*p.zw N m t q)) +
    p.rootRatio N m t q * (p.mask N m t q*p.L N m t q*
      (p.mask N m t q*p.L N m t q*p.bw N m t q)) - p.pw N m t q) = _
  rw [e.L,e.zw,e.bw,e.pw,e.pulse_root,add_sub_cancel,← e.weighted_root]
  rw [e.mask_eq]
  rcases e.cut with i|⟨h,b,_,_,j⟩
  · rw [i]; ring
  · rw [h,b,j]; ring

theorem origin_mass : spanR u * p.startMass J κ N m t q=u.originP := by
  change spanR u * (p.localInv J κ N m t q*p.centerMass N m t q+p.endMass J κ N m t q)=_
  rw [e.inv_eq,e.origin_end,div_mul_eq_mul_div,e.origin_center,←add_div,
    mul_div_cancel₀ _ e.span.ne',Site.originP]
  ring

end AtPoint

end

/-! ## Recombination of the two height components at every angle -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

namespace AtPoint
variable (e : AtPoint p J κ N m t q u)
include e
variable (z : Coordinates u.d (spanR u) (pieces k N x t q) v)
include z

theorem height_low :
    let f := pieces k N x t q
    p.heightLow k J κ N m x t q =
      u.c*((u.slope v-u.d*u.c)/spanR u*f (.quotient false)) -
      (u.Lq+u.d*u.s)*(spanR u*v.B) - u.strain v*f (.second false) := by
  let f := pieces k N x t q
  change cos q * (p.displacement k J κ N m x t q * f (.quotient false)) -
    (p.Lq N m t q+depth J κ N m t q*sin q)*f .density -
    p.strain k J κ N m x t q*f (.second false) = _
  dsimp only [f]
  rw [e.cosine,e.read_shift z,e.Lq,e.time,e.sine,z.density,e.read_strain z]

theorem height_high :
    let f := pieces k N x t q
    p.heightHigh k J κ N m x t q =
      u.c*((u.slope v-u.d*u.c)/spanR u*f (.quotient true)) -
      u.zq*v.B - (u.y+u.w-u.d*u.s)*v.A + u.c*(u.b/u.s)*v.Yq -
      u.strain v*f (.second true) - u.ε*(v.Y*v.A) := by
  let f := pieces k N x t q
  change cos q * (p.displacement k J κ N m x t q * f (.quotient true)) -
    p.zq N m t q*(p.localInv J κ N m t q*f .density) -
    (p.y N m t q+p.w N m t q-depth J κ N m t q*sin q)*f .turn +
    cos q*p.cut N m t q*p.b N m t q*f .slope -
    p.strain k J κ N m x t q*f (.second true) -
    p.eps N m t q*(f .height*f .turn) = _
  dsimp only [f]
  rw [e.cosine,e.read_shift z,e.bend,e.inv_eq,z.density,e.height,e.w,e.time,e.sine,z.turn,
    e.density,z.slope,e.read_strain z,e.eps,z.height,← e.cut_eq]
  have i := e.span
  field_simp
  linear_combination -spanR u*v.B*e.mask_bend

theorem height_row : p.rightG k J κ N m x t q=u.G v := by
  change (width J κ N m t q)⁻¹*(2*p.heightLow k J κ N m x t q)+
    (p.startHeight N m t q+2*p.heightHigh k J κ N m x t q)=_
  rw [e.width_eq,e.origin_height,e.height_low z,e.height_high z,Site.G,Site.slope,
    Site.strain,← z.second]
  have i := e.span
  field_simp
  linear_combination 2*u.c*(u.z+u.L+u.ε*v.Yq-u.d*u.c)*z.quotient

end AtPoint

end

/-! ## Recombination of the moving mass and the fixed slow square -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

namespace AtPoint
variable (e : AtPoint p J κ N m t q u)
include e
variable (z : Coordinates u.d (spanR u) (pieces k N x t q) v)
include z

theorem safe_root (h : Safe k J κ N m p x) :
    0<u.metric v ∧ (u.metric v)^2=1+2*u.strain v := by
  have i := h.strain t q
  rw [e.read_strain z] at i
  have n : 0<1+2*u.strain v := by linarith
  exact ⟨sqrt_pos.mpr n,sq_sqrt n.le⟩

theorem secant :
    1+invPart (p.average k J κ) N m x t q = 2/(u.metric v+u.D) := by
  change 1+((1+p.average k J κ N m x t q)⁻¹-1)=_
  rw [add_sub_cancel,e.read_average z,inv_div]

theorem secant_id (h : Safe k J κ N m p x) :
    u.metric v-u.D = u.ε*v.B*(2/(u.metric v+u.D)) := by
  obtain ⟨b,i⟩ := e.safe_root z h
  have n := add_pos b e.root
  rw [Site.strain] at i
  field_simp
  linarith [e.power]

theorem density_factor :
    p.densityFactor k J κ N m x t q =
      (u.speedSq v * (2/(u.metric v+u.D))-u.M)/spanR u^2 := by
  let V := invPart (p.average k J κ) N m x t q
  let U := p.squareShift k J κ N m x t q
  change U + massWeight J κ N m t q / width J κ N m t q^2 * V + U*V=_
  dsimp only [U,V]
  rw [e.mass_eq,e.width_eq,e.read_square z,←e.secant z]
  ring

theorem slope_factor :
    p.slopeFactor k J κ N m x t q =
      (u.D*(u.slope v+(u.z+u.L))-2*u.d*u.c)/spanR u := by
  let S := p.displacement k J κ N m x t q + p.slopeShift J κ N m t q
  change S + 2*(relativeCos J κ N m t q * p.pulseRoot N m x t q) + p.pulseRoot N m x t q*S=_
  dsimp only [S]
  rw [e.read_shift z,e.slope_shift,e.cos_eq,e.pulse_field]
  ring

theorem mass_row (h : Safe k J κ N m p x) : p.rightP k J κ N m x t q=u.excess v := by
  change width J κ N m t q * (p.startMass J κ N m t q +
    (p.densityFactor k J κ N m x t q*pieces k N x t q .density+
      p.slopeFactor k J κ N m x t q*pieces k N x t q .slope)) +
    SlowSource.squareData m J N κ t q=_
  rw [e.width_eq,e.square,mul_add,e.origin_mass,e.density_factor z,e.slope_factor z,
    z.density,z.slope,Site.mass_split u v e.exp,e.secant_id z h,Site.linear]
  have m : u.ε*v.B*(2/(u.metric v+u.D))/u.ε=v.B*(2/(u.metric v+u.D)) := by
    rw [mul_assoc,mul_div_cancel_left₀ _ e.exp]
  rw [m]
  have i := e.span
  have j := add_pos (e.safe_root z h).1 e.root
  field_simp
  ring

end AtPoint

end

/-! ## The pulse quotient is used only on the interior support -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

namespace AtPoint
variable (e : AtPoint p J κ N m t q u)
include e
variable (z : Coordinates u.d (spanR u) (pieces k N x t q) v)
include z

theorem flux_slope :
    p.fluxSlope k N m x t q = (p.mask N m t q*u.L+u.ε*v.Yq)*(u.I/u.ε) := by
  change p.mask N m t q*p.L N m t q*p.iw N m t q+
    p.eps N m t q*(pieces k N x t q .slope*p.iw N m t q)=_
  rw [e.L,e.iw,e.eps,z.slope]; ring

theorem flux_density :
    p.fluxDensity k J κ N m x t q = u.ε*(p.mask N m t q*v.B*(u.I/u.ε)) := by
  change p.eps N m t q * (p.localInv J κ N m t q * pieces k N x t q .density*p.iw N m t q)=_
  rw [e.eps,e.inv_eq,z.density,e.iw]
  have h := e.span
  field_simp

theorem flux_square :
    let W := p.mask N m t q*u.L+u.ε*v.Yq
    p.fluxSquare k N m x t q = p.cut N m t q ^2*((u.z+W)^2-u.z^2)*(u.I/u.ε) := by
  change p.cut N m t q*p.cut N m t q*((p.z N m t q+p.z N m t q+
    p.mask N m t q*p.L N m t q)*p.fluxSlope k N m x t q+
    p.eps N m t q*pieces k N x t q .slope*p.fluxSlope k N m x t q)=_
  rw [e.slope,e.L,e.flux_slope z,e.eps,z.slope]
  ring

theorem flux_off (h : u.I=0) : p.fluxLoss k J κ N m x t q=0 := by
  change p.localInv J κ N m t q*((1+p.contrast k J κ N m x t q)*
    ((1+invPart p.pulseRoot N m x t q)*
      ((1+invPart (p.average k J κ) N m x t q)*p.fluxDensity k J κ N m x t q+
      (1+p.expansion k J κ N m x t q)*((1+invPart (frozen p.pulseSquare) N m x t q)*
      p.fluxSquare k N m x t q))))=_
  simp only [e.flux_density z,e.flux_square z,h,zero_div,mul_zero,add_zero]

theorem real_mass_pos (h : Safe k J κ N m p x) : 0<u.mass v := by
  have i := h.denominator t q
  rw [e.read_denominator z] at i
  simpa using (lt_div_iff₀ e.mass).mp i

end AtPoint

end

/-! ## The localized flux difference equals the difference of the two physical inverses -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

theorem interior_ratio {z s a : ℝ} (p : s*a=1) :
    (1+(a*z)*(a*z))⁻¹*a^2 = (s^2+z^2)⁻¹ := by
  have n : s≠0 := left_ne_zero_of_mul_eq_one p
  have b : 0<1+a*z*(a*z) := by nlinarith [sq_nonneg (a*z)]
  have c : 0<s^2+z^2 := by positivity
  rw [← inv_eq_of_mul_eq_one_right p] at b ⊢
  field_simp

theorem flux_algebra {S M Z D d I : ℝ} (a : 0<S) (b : 0<Z) (c : 0<D) (e : 0<d) :
    (M/(D*S))*(d⁻¹*((D-d)*I + D*(Z⁻¹*((S-Z)*I)))) =
      I*(M/(d*Z)-M/(D*S)) := by
  field_simp
  ring

namespace AtPoint
variable (e : AtPoint p J κ N m t q u)
variable (z : Coordinates u.d (spanR u) (pieces k N x t q) v)
include e z

theorem flux_on (h : Safe k J κ N m p x) (a : u.s*p.cut N m t q=1) :
    spanR u*p.fluxLoss k J κ N m x t q = u.I/u.ε*(u.M/u.premass-u.speedRatio v) := by
  have b : u.s≠0 := left_ne_zero_of_mul_eq_one a
  have mask : p.mask N m t q=1 := (e.mask_eq).trans a
  have w : 1+invPart p.pulseRoot N m x t q=u.D⁻¹ := by
    change 1+((1+p.pulseRoot N m x t q)⁻¹-1)=_
    rw [add_sub_cancel,e.pulse_field,add_sub_cancel]
  have j : 1+invPart (frozen p.pulseSquare) N m x t q =
      (1+(p.cut N m t q*u.z)*(p.cut N m t q*u.z))⁻¹ := by
    change 1+((1+(p.cut N m t q*p.z N m t q)*(p.cut N m t q*p.z N m t q))⁻¹-1)=_
    rw [e.slope,add_sub_cancel]
  have d : 0<u.speedSq v := by unfold Site.speedSq; positivity
  have f : 0<u.s^2+u.z^2 := by positivity
  change spanR u*(p.localInv J κ N m t q*((1+p.contrast k J κ N m x t q)*
    ((1+invPart p.pulseRoot N m x t q)*
      ((1+invPart (p.average k J κ) N m x t q)*p.fluxDensity k J κ N m x t q+
      (1+p.expansion k J κ N m x t q)*((1+invPart (frozen p.pulseSquare) N m x t q)*
      p.fluxSquare k N m x t q)))))=_
  rw [e.inv_eq,e.read_contrast z,w,e.secant z,e.flux_density z,e.read_root z,
    add_sub_cancel,j,e.flux_square z,mask,one_mul,one_mul,←mul_assoc,mul_div_cancel₀ _ e.span.ne',
    one_mul]
  have g := flux_algebra (M:=u.M) (I:=u.I/u.ε) d f (e.safe_root z h).1 e.root
  refine Eq.trans ?_ g
  rw [e.secant_id z h,← interior_ratio (z:=u.z) a]
  unfold Site.speedRatio Site.mass Site.speedSq Site.slope
  ring

theorem flux_row (h : Safe k J κ N m p x) :
    p.rightJ k J κ N m x t q=u.J v := by
  have l : spanR u*p.fluxLoss k J κ N m x t q = u.I/u.ε*(u.M/u.premass-u.speedRatio v) := by
    rcases e.cut with a|a
    · exact e.flux_on z h a
    rw [e.flux_off z a.2.2.2.1,a.2.2.2.1,zero_div,mul_zero,zero_mul]
  change p.contrast k J κ N m x t q * pieces k N x t q (.current false)+
    width J κ N m t q*(p.contrast k J κ N m x t q * pieces k N x t q (.current true)-
    p.fluxLoss k J κ N m x t q)=_
  rw [e.width_eq,mul_sub,l,Site.J,←z.current,← e.read_contrast z]
  ring

end AtPoint

end

/-! ## Past matching of all three physical right-hand sides for the same path -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

structure Agrees (A : Setup) (s : ℝ → State) (t q : ℝ) (G J P : ℝ → ℝ → ℝ) : Prop where
  height : G t q=(A.input t q).G (path s t q)
  flux : J t q=(A.input t q).J (path s t q)
  mass : P t q=(A.input t q).excess (path s t q)

theorem agree (e : Extension A p) (h : Solved k A.J A.κ A.N A.S p x s)
    (b : t≤0) (q : ℝ) :
    Agrees A s t q (p.rightG k A.J A.κ A.N A.S x)
      (p.rightJ k A.J A.κ A.N A.S x) (p.rightP k A.J A.κ A.N A.S x) := by
  have f := e.at_point b q
  have g := coordinates h.records t q
  have i : SlowHeat.Parameters.thickness A.S A.J A.N A.κ t=A.d t := past_depth A b q
  rw [i] at g
  exact ⟨f.height_row g,f.flux_row g h.safe,f.mass_row g h.safe⟩

end

end ChartRecovery

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.origin_height
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.origin_mass
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.height_low
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.height_high
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.height_row
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.safe_root
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.secant_id
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.density_factor
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.slope_factor
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.mass_row
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.flux_off
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.real_mass_pos
#print axioms MigrationGeometry.Carrier.ChartRecovery.interior_ratio
#print axioms MigrationGeometry.Carrier.ChartRecovery.flux_algebra
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.flux_on
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.flux_row
#print axioms MigrationGeometry.Carrier.ChartRecovery.agree
