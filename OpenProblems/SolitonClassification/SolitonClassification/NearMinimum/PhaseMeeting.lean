import SolitonClassification.NearMinimum.PhysicalLaunch

/-! # Exact matching through the periodic seam -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b k a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile} {f : ℝ → ℝ}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Spiral.Frame (mag root along across impact)

namespace Placed
variable (q : Placed l p x e r R)
include q

theorem amplitude (σ b t : ℝ) (X : ℝ → ℝ) :
    fraction r R*(l.view σ b X).m t=
    (root (jet p (place x e r (X t)))/t)^3/R := by
  change (1+r)/R*(root (l.curve (X t))/t)^3=_
  have h := q.length
  rw [q.read,root_scale q.sign (Radial.shrink_pos h).le,mul_div_assoc,mul_pow,
    Radial.cube h]
  have a : 0<1+r := by positivity
  rw [←mul_assoc,div_mul_eq_mul_div,mul_inv_cancel₀ a.ne']
  ring

theorem longitudinal (σ b t : ℝ) (X : ℝ → ℝ) :
    fraction r R*(l.view σ b X).W t=
    -e*along (jet p (place x e r (X t)))/R := by
  change (1+r)/R* -along (l.curve (X t))=_
  have h := q.length
  have i := q.sign
  have v : e≠0 := fun a => by simp [a] at i
  rw [q.read,along_scale (mul_ne_zero v (Radial.shrink_pos h).ne'),Radial.signed_cube i h]
  have a : 0<1+r := by positivity
  have u := q.ref
  field_simp

theorem transverse (σ b : ℝ) (j : 0<t) (X : ℝ → ℝ) :
    l.P⁻¹*(l.view σ b X).impact t=
    e*rate R^2*impact (jet p (place x e r (X t))) := by
  have i : (l.view σ b X).impact t=impact (l.curve (X t)) := by
    change t*(root (l.curve (X t))/t)*_=_
    rw [mul_div_cancel₀ _ j.ne']
    rfl
  rw [i,q.read,impact_scale q.sign (Radial.shrink_pos q.length),q.power,
    ←power_cancel q.length R]
  ring

end Placed

/-- The two orientations see one physical jet and one physical tangent
at the common point. -/
theorem meet (a : Placed l p x 1 r R) (c : Placed l' p x (-1) s R)
    (i : 0<b) (j : 0≤X b) (k : 0≤X' b) (σ τ : ℝ)
    (m : jet p (place x 1 r (X b))=jet p (place x (-1) s (X' b)))
    (h : p.T (place x 1 r (X b))=p.T (place x (-1) s (X' b))) :
    Meet b (fraction r R) (fraction s R)
      (Center.angle (leg p x 1) (time r)) (Center.angle (leg p x (-1)) (time s))
      (l.view σ b X) (l'.view τ b X') := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [a.amplitude,c.amplitude,m]
  · rw [a.longitudinal,c.longitudinal,m];ring
  · change l.P⁻¹*_= -(l'.P⁻¹*_)
    rw [a.transverse _ _ i,c.transverse _ _ i,m];ring
  rw [Launch.view_end,Launch.view_end]
  rw [a.tangent j,c.tangent k] at h
  exact mul_left_cancel₀ (show p.T x≠0 by
    intro v;have u := tangent_unit p x;rw [v,norm_zero] at u;exact zero_ne_one u) h

end Cubic

end

/-! ## Matching at equal slow parameters across the periodic seam -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b k a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile} {f : ℝ → ℝ}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Radial (run site)
open Excess.Winding (clock)
variable {u' r' : ℝ}

def span (p : Profile) (r u t : ℝ) := D*p.A*(t-u)/shrink r

theorem span_nonneg (p : Profile) (i : 0≤r) (h : u≤t) : 0≤span p r u t :=
  div_nonneg (mul_nonneg (mul_pos D_pos p.Ap).le (sub_nonneg.mpr h)) (Radial.shrink_pos i).le

theorem at_span (i : e^2=1) (p : Profile) (x u t : ℝ) (h : 0≤run p x e u) :
    place x e (run p x e u) (span p (run p x e u) u t)=site p e t := by
  unfold place span
  rw [mul_assoc,mul_div_cancel₀ _ (Radial.shrink_pos h).ne',
    ←Radial.run_diff p i x u t,←Radial.place i p x t,Radial.base,Radial.base]
  ring

theorem jet_site (p : Profile) (i : e^2=1) (t : ℝ) :
    jet p (site p e t)=jet p (clock p e t) := by
  rcases (show e=1 ∨ e= -1 by exact sq_eq_one_iff.mp i) with rfl|rfl
  · rw [Radial.right,jet_periodic p]
  rw [Radial.left]

theorem T_site (p : Profile) (i : e^2=1) (t : ℝ) :
    p.T (site p e t)=p.T (clock p e t) := by
  have h : Function.Periodic p.T p.c.period := p.c.lowBendingCurve.tangent_periodic
  rcases (show e=1 ∨ e= -1 by exact sq_eq_one_iff.mp i) with rfl|rfl
  · rw [Radial.right,h]
  rw [Radial.left]

theorem meet_site (a : Placed l p x 1 (run p x 1 u) R)
    (c : Placed l' p x (-1) (run p x (-1) u') R)
    (i : 0<b) (j : u≤s) (k : u'≤t) (σ τ : ℝ)
    (m : X b=span p (run p x 1 u) u s)
    (n : X' b=span p (run p x (-1) u') u' t)
    (h : parameter 1 s=parameter (-1) t) :
    Meet b (fraction (run p x 1 u) R) (fraction (run p x (-1) u') R)
      (Center.angle (leg p x 1) (time (run p x 1 u)))
      (Center.angle (leg p x (-1)) (time (run p x (-1) u')))
      (l.view σ b X) (l'.view τ b X') := by
  apply meet a c i (m.symm ▸ span_nonneg p a.length j) (n.symm ▸ span_nonneg p c.length k)
  · rw [m,n,at_span a.sign _ _ _ _ a.length,at_span c.sign _ _ _ _ c.length,
      jet_site p a.sign,jet_site p c.sign,clock,clock,h]
  rw [m,n,at_span a.sign _ _ _ _ a.length,at_span c.sign _ _ _ _ c.length,
    T_site p a.sign,T_site p c.sign,clock,clock,h]

end Cubic

end

/-! ## Physical meeting for two oriented families -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b k a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile} {f : ℝ → ℝ}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Radial (run site)
open Excess.Winding (clock)
variable {u' r' : ℝ}

variable {P : ℕ → Profile} {y u j r s R : ℕ → ℝ} {X Y : ℕ → ℝ → ℝ}

/-- The two slow inverse phase charts only need to meet in the slow
parameter. Periodicity supplies the jet and tangent identities. -/
theorem physical_matches (h : Tendsto R atTop atTop)
    (a : ∀ᶠ n in atTop, 0≤run (P n) (y n) 1 (u n))
    (c : ∀ᶠ n in atTop, 0≤run (P n) (y n) (-1) (j n))
    (m : ∀ᶠ n in atTop, u n≤r n ∧ X n (edge (R n))=
      span (P n) (run (P n) (y n) 1 (u n)) (u n) (r n))
    (l : ∀ᶠ n in atTop, j n≤s n ∧ Y n (edge (R n))=
      span (P n) (run (P n) (y n) (-1) (j n)) (j n) (s n))
    (p : ∀ᶠ n in atTop, parameter 1 (r n)=parameter (-1) (s n))
    (σ τ : ℝ) :
    Matches (edge ∘ R) (ratio R (Radial.family P y 1 u)) (ratio R (Radial.family P y (-1) j))
      (Radial.family P y 1 u).angle (Radial.family P y (-1) j).angle
      (observed R (Radial.family P y 1 u) σ X) (observed R (Radial.family P y (-1) j) τ Y) := by
  filter_upwards [h.eventually (eventually_gt_atTop 0),
    (edge_long h).eventually (eventually_gt_atTop 0),a,c,m,l,p] with n i z w v t d e
  exact meet_site (placed (by norm_num) w i) (placed (by norm_num) v i) z t.1 d.1 σ τ t.2 d.2 e

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Placed.amplitude
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Placed.transverse
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.meet
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.at_span
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.meet_site
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.physical_matches
