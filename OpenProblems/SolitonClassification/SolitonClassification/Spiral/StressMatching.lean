import SolitonClassification.Spiral.RegularDrift

/-! # Lower stress growth and a matching estimate uniform in the end time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

variable {M C : ℝ}

namespace Budget
variable (h : Budget M C)
include h

theorem H_rate (e : Solves (driven a (a*b)) w) (g : Band M a b (w s))
    (j : 1/4 ≤ lengthSq (w s)) (v : |a*mag (w s)|≤ 1/100)
    (r : 1≤mag (w s)) (p : 100*C≤mag (w s)) :
    ∃ d, HasDerivAt (fun t => Hc (w t)) d s ∧ 1/24 ≤ d := by
  have n := norm_sq g.pos
  have l : 1/12 ≤ meanGain (along (w s)) (across (w s)) := by
    unfold meanGain
    linarith only [n,j,sq_nonneg (along (w s))]
  have k := mul_le_mul v (longitudinal_bound g.pos g.pitch) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at k
  have u := positive g.pos
  have m : 1≤root (w s) := by nlinarith only [u,root_sq (w s),r]
  have y : mag (w s) ≤ root (w s)^3 := by
    rw [←root_sq]
    exact pow_le_pow_right₀ m (by decide)
  have z : -(1/100) ≤ cost a b (w s) 3 / root (w s)^3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [y,p,(abs_le.mp (h.bound g 3)).1]
  exact ⟨_,dHc e g.pos,by linarith only [l,(abs_le.mp k).2,z]⟩

end Budget

structure Zone (M a b : ℝ) (z : Vector4) : Prop where
  pitch : |b|≤1
  upper : lengthSq z ≤ M^2
  lower : 1/4≤lengthSq z
  small : |a*mag z| ≤ 1/100

def gate (M C : ℝ) := M*(100*C+1)

namespace Budget
variable (h : Budget M C)
include h

theorem m_pos : 0<M := by linarith only [h.size]
theorem gate_pos : 0<gate M C := by
  have m := h.m_pos
  have p := h.pos
  unfold gate
  positivity

theorem large (g : Zone M a b z) (d : gate M C ≤ drop z) :
    Band M a b z ∧ 100*C+1 ≤ mag z := by
  have p := h.m_pos
  have f : 0<mag z := by
    by_contra! j
    have k : mag z=0 := le_antisymm j (mag0 z)
    have i := frame_sq z
    rw [k] at i
    have a : 0< -rad z := h.gate_pos.trans_le d
    nlinarith only [i,sq_nonneg (side z),sq_pos_of_pos a]
  have y : Band M a b z :=
    ⟨f,g.pitch,g.upper,g.small.trans (by linarith only [h.size])⟩
  exact ⟨y,le_of_mul_le_mul_left (d.trans (y.project p.le)) p⟩

end Budget
end Frame

end

/-! ## The lower threshold cannot be lost on an interval of small macroscopic stress -/

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

variable {M C : ℝ}

namespace Budget
variable (h : Budget M C)
include h

theorem rise (e : Solves (driven a (a*b)) w) (j : s≤t)
    (g : ∀ x ∈ Icc s t, Zone M a b (w x)) (d : ∀ x ∈ Icc s t, gate M C ≤ drop (w x)) :
    drop (w s) - 2*C + (t-s)/24 ≤ drop (w t) := by
  have p (x) (i : x ∈ Icc s t) := h.large (g x i) (d x i)
  have n (x) (i : x ∈ Icc s t) : 1 ≤ mag (w x) := by linarith only [(p x i).2,h.pos]
  have u := Ray.rises (f := fun x => Hc (w x)-x/24) j (by
    intro x i
    obtain ⟨l,y,v⟩ := h.H_rate e (p x i).1 (g x i).lower (g x i).small (n x i)
      (by linarith only [(p x i).2])
    exact ⟨_,y.sub ((hasDerivAt_id' x).div_const 24),sub_nonneg.mpr v⟩)
  have k (x) (i : x ∈ Icc s t) := abs_le.mp (h.jumpH (p x i).1 (n x i))
  linarith only [u,(k s (left_mem_Icc.mpr j)).1,(k t (right_mem_Icc.mpr j)).2]

theorem carry (e : Solves (driven a (a*b)) w) (j : s≤t)
    (g : ∀ x ∈ Icc s t, Zone M a b (w x)) (d : gate M C+2*C < drop (w s)) :
    gate M C < drop (w t) ∧ drop (w s)-2*C+(t-s)/24 ≤ drop (w t) := by
  have c : ContinuousOn (fun x => -drop (w x)) (Icc s t) :=
    (drop_c.comp (continuous_iff_continuousAt.mpr (fun x => (e x).continuousAt))).neg.continuousOn
  have f := Ray.fence c (show -drop (w s) < -(gate M C) by linarith only [d,h.pos])
    (by
      intro r i k
      have a := h.rise e i.1 (fun x l => g x ⟨l.1,l.2.trans i.2⟩) (fun x l =>
        neg_le_neg_iff.mp (k x l))
      linarith only [d,a,i.1])
  exact ⟨neg_lt_neg_iff.mp (f t (right_mem_Icc.mpr j)),
    h.rise e j g (fun x i => (neg_lt_neg_iff.mp (f x i)).le)⟩

theorem lower (e : Solves (driven a (a*b)) w) (j : s≤t)
    (g : ∀ x ∈ Icc s t, Zone M a b (w x)) (d : gate M C+2*C < drop (w s)) :
    Band M a b (w t) ∧ gate M C+(t-s)/24 ≤ M*mag (w t) := by
  obtain ⟨f,l⟩ := h.carry e j g d
  have b := (h.large (g t (right_mem_Icc.mpr j)) f.le).1
  exact ⟨b,le_trans (by linarith only [d,l]) (b.project h.m_pos.le)⟩

end Budget
end Frame

end

/-! ## Continuity of the regular drift, including zero stress -/

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

variable {M C : ℝ}

theorem shape_small (z : Vector4) : shape z^2/2 ≤ 1 := by
  rcases (mag0 z).eq_or_lt with g|g
  · simp [shape,root,←g]
  nlinarith only [osc g,sq_nonneg (slope z),sq_nonneg (shape z^2/2-1)]

theorem drift_bound (z : Vector4) : |drift z| ≤ root z := by
  have p : 0≤root z := Real.sqrt_nonneg _
  rw [drift,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right p (shape_small z)

theorem drift_continuous : Continuous drift := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases (mag0 z).eq_or_lt with h|h
  · have u : root z = 0 := by simp [root,←h]
    have d : drift z=0 := by simp [drift,u]
    change Tendsto drift _ _
    rw [d]
    exact squeeze_zero_norm (fun x => (Real.norm_eq_abs _).le.trans (drift_bound x))
      (u ▸ (root_c.tendsto z) : Tendsto root (𝓝 z) (𝓝 0))
  exact drift_c h

def flux (w : ℝ → Vector4) (s : ℝ) := ∫ x in (0:ℝ)..s, drift (w x)

theorem flux_d (e : Solves (driven a b) w) (s : ℝ) :
    HasDerivAt (flux w) (drift (w s)) s := by
  have c : Continuous (fun t => drift (w t)) :=
    drift_continuous.comp (continuous_iff_continuousAt.mpr (fun t => (e t).continuousAt))
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

def residual (a b : ℝ) (w : ℝ → Vector4) (t : ℝ) :=
  impact (w t) - a*b*flux w t

end Frame

end

/-! ## A uniform matching bound on arbitrarily long intervals -/

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

variable {M C : ℝ}

namespace Budget
variable (h : Budget M C)
include h

theorem corrected_tail {D : ℝ} (d : 0<D) (e : Solves (driven a (a*b)) w)
    (p : 0<s) (j : s≤t)
    (g : ∀ x ∈ Icc s t, Band M a b (w x) ∧ x≤D*mag (w x)) :
    |(Jc a (w t)-a*b*flux w t)-(Jc a (w s)-a*b*flux w s)| ≤ C*D^2/s := by
  have k := h.pos
  have f := Ray.envelope_diff (f := fun x => Jc a (w x)-a*b*flux w x)
    (g := fun x => -(C*D^2/x)) j (by
      intro x i
      have n := p.trans_le i.1
      obtain ⟨y,l⟩ := g x i
      obtain ⟨v,o,r⟩ := h.J_rate e y
      have u : HasDerivAt (fun x => -(C*D^2/x)) (C*D^2/x^2) x := by
        apply (((hasDerivAt_const x (C*D^2)).div (hasDerivAt_id' x) n.ne').neg).congr_deriv
        ring
      refine ⟨_,_,o.sub ((flux_d e x).const_mul (a*b)),u,r.trans ?_⟩
      rw [div_le_div_iff₀ (sq_pos_of_pos y.pos) (by positivity)]
      simpa only [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ n.le l 2) k.le)
  have n := p.trans_le j
  linarith only [f,show 0≤C*D^2/t by positivity]

theorem tail {D : ℝ} (d : 0<D) (e : Solves (driven a (a*b)) w)
    (p : 0<s) (j : s≤t)
    (g : ∀ x ∈ Icc s t, Band M a b (w x) ∧ x≤D*mag (w x)) :
    |residual a b w t-residual a b w s| ≤ C*(D^2+2*D)/s := by
  have k (x) (i : x ∈ Icc s t) : |Jc a (w x)-impact (w x)| ≤ C*D/s := by
    obtain ⟨u,v⟩ := g x i
    apply (h.jumpJ u).trans
    rw [div_le_div_iff₀ u.pos p]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (i.1.trans v) h.pos.le
  have l := abs_le.mp (k s (left_mem_Icc.mpr j))
  have r := abs_le.mp (k t (right_mem_Icc.mpr j))
  have y := abs_le.mp (h.corrected_tail d e p j g)
  unfold residual
  rw [abs_le,show C*(D^2+2*D)/s=C*D^2/s+2*(C*D/s) by ring]
  constructor <;> linarith only [l,r,y]

theorem scale {x : ℝ} (e : Solves (driven a (a*b)) w)
    (g : ∀ y ∈ Icc s t, Zone M a b (w y)) (d : gate M C+2*C < drop (w s))
    (i : x ∈ Icc s t) (u : 2*s≤x) : Band M a b (w x) ∧ x≤(48*M)*mag (w x) := by
  have k := h.lower e i.1 (fun y j => g y ⟨j.1,j.2.trans i.2⟩) d
  exact ⟨k.1,by linarith only [h.gate_pos,u,k.2]⟩

end Budget
end Frame

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Frame.Budget.H_rate
#print axioms ClosedSimilarity.Limits.Spiral.Frame.Budget.large
#print axioms ClosedSimilarity.Limits.Spiral.Frame.Budget.carry
#print axioms ClosedSimilarity.Limits.Spiral.Frame.Budget.lower
#print axioms ClosedSimilarity.Limits.Spiral.Frame.drift_continuous
#print axioms ClosedSimilarity.Limits.Spiral.Frame.flux_d
#print axioms ClosedSimilarity.Limits.Spiral.Frame.Budget.tail
#print axioms ClosedSimilarity.Limits.Spiral.Frame.Budget.scale
