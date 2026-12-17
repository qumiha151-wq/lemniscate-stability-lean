import SolitonClassification.Contact.Curvature
import SolitonClassification.ArcConclusion

/-! Drawings at any scale, a common projection and local inverses. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

open Shooting Images

/-- An arbitrary similarity placement of a normalized traversal. The
parameter still measures length before the change of scale. -/
structure Drawing where
  m : Marked
  cuboid : Box m m.curve.period
  z : ℝ → ℂ
  speed : ℝ
  hand : ℝ
  flip : |hand|=1
  reg : Regular z speed
  turn : Turns z (fun t => hand*m.curve.k t)
  cycle : Function.Periodic z m.curve.period

namespace Drawing

variable (Z : Drawing) (e : ℂ) (s : ℝ)

abbrev L := Z.m.curve.period

theorem length_pos : 0<Z.L := Z.m.curve.period_pos
theorem positive : 0<Z.speed := Z.reg.pos

def T := deriv Z.z s/(Z.speed:ℂ)
def x := (e*Z.z s).re
def y := (e*Z.z s).im
def h := (e*Z.T s).re
def v := (e*Z.T s).im

theorem unit : ‖Z.T s‖=1 := by
  simp only [T,norm_div,Complex.norm_real,Real.norm_eq_abs,Z.reg.rate,
    abs_of_pos Z.positive,div_self Z.positive.ne']

theorem h_cap : |Z.h e s|≤‖e‖ := by
  simpa only [h,norm_mul,Z.unit s,mul_one] using Complex.abs_re_le_norm (e*Z.T s)

theorem v_cap : |Z.v e s|≤‖e‖ := by
  simpa only [v,norm_mul,Z.unit s,mul_one] using Complex.abs_im_le_norm (e*Z.T s)

theorem dz : HasDerivAt (fun t => e*Z.z t)
    ((Z.speed:ℂ)*(e*Z.T s)) s := by
  apply ((Z.reg.derivative s).const_mul e).congr_deriv
  have a := Z.positive.ne'
  unfold T
  rw [mul_left_comm (Z.speed:ℂ),mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr a)]

theorem dx : HasDerivAt (Z.x e) (Z.speed*Z.h e s) s := by
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (Z.dz e s)).congr_deriv
  simp [h,Complex.mul_re]

theorem dy : HasDerivAt (Z.y e) (Z.speed*Z.v e s) s := by
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (Z.dz e s)).congr_deriv
  simp [v,Complex.mul_im]

theorem dt : HasDerivAt (fun t => e*Z.T t)
    (↑(Z.hand*Z.m.curve.k s)*Complex.I*(e*Z.T s)) s := by
  apply (((Z.turn s).div_const (Z.speed:ℂ)).const_mul e).congr_deriv
  unfold T
  ring

theorem dh : HasDerivAt (Z.h e) (-(Z.hand*Z.m.curve.k s)*Z.v e s) s := by
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (Z.dt e s)).congr_deriv
  simp [v,Complex.mul_re,Complex.mul_im]

theorem dv : HasDerivAt (Z.v e) (Z.hand*Z.m.curve.k s*Z.h e s) s := by
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (Z.dt e s)).congr_deriv
  simp [h,Complex.mul_re,Complex.mul_im]

end Drawing

end

section

theorem common_axis {u v : ℂ} (a : ‖u‖=1) (b : ‖v‖=1) :
    ∃ e : ℂ, e≠0 ∧ ‖e‖≤2 ∧ 1≤|(e*u).re| ∧ 1≤|(e*v).re| := by
  have i : (conj u * u).re=1 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,a,one_pow]
  have j : (conj v * v).re=1 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,b,one_pow]
  have k : (conj u * v).re=(conj v * u).re := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have good (e : ℂ) (p : 1≤|(e*u).re|) : e≠0 := by
    intro z; rw [z] at p; norm_num at p
  rcases le_total 0 (conj u * v).re with d|d
  · have p : 1≤|( (conj u + conj v)*u).re| := by
      rw [add_mul,Complex.add_re,i,←k]
      exact le_trans (by linarith only [d]) (le_abs_self _)
    refine ⟨_,good _ p,?_,p,?_⟩
    · simpa only [Complex.norm_conj,a,b,one_add_one_eq_two] using norm_add_le (conj u) (conj v)
    · rw [add_mul,Complex.add_re,j]
      exact le_trans (by linarith only [d]) (le_abs_self _)
  · have p : 1≤|((conj u - conj v)*u).re| := by
      rw [sub_mul,Complex.sub_re,i,←k]
      exact le_trans (by linarith only [d]) (le_abs_self _)
    refine ⟨_,good _ p,?_,p,?_⟩
    · simpa only [Complex.norm_conj,a,b,one_add_one_eq_two] using norm_sub_le (conj u) (conj v)
    · rw [sub_mul,Complex.sub_re,j]
      exact le_trans (by linarith only [d]) (neg_le_abs _)

namespace Drawing
variable {Z : Drawing} {e : ℂ} {s t ℓ : ℝ}

theorem horizontal (E : ‖e‖≤2) (p : 1≤|Z.h e s|) (w : 8*Z.L*ℓ≤1)
    (h : t∈Ioo (s-ℓ) (s+2*ℓ)) : 1/2≤|Z.h e t| := by
  have l := Z.length_pos
  have a (x) : |-(Z.hand*Z.m.curve.k x)*Z.v e x|≤Z.L*2 := by
    rw [abs_mul,abs_neg,abs_mul,Z.flip,one_mul]
    exact mul_le_mul (Z.cuboid.k x) ((Z.v_cap e x).trans E) (abs_nonneg _) l.le
  have j : |t-s|≤2*ℓ := abs_le.mpr ⟨by linarith [h.1,h.2],by linarith [h.2]⟩
  have r := (diff_control (Z.dh e) a s t).trans (mul_le_mul_of_nonneg_left j (by positivity))
  rw [abs_sub_comm] at r
  linarith only [p,r,w,abs_sub_abs_le_abs_sub (Z.h e s) (Z.h e t)]

theorem projected (E : ‖e‖≤2) (Z : Drawing) (s t : ℝ) :
    |Z.x e t-Z.x e s| ≤ 2*Z.speed*|t-s| := by
  apply diff_control (Z.dx e) _ s t
  intro x
  rw [abs_mul,abs_of_pos Z.positive,mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((Z.h_cap e x).trans E) Z.positive.le

end Drawing

end

section

open Function
variable {D : Set ℝ} {f g : ℝ → ℝ}

theorem injective (c : D.OrdConnected)
    (d : ∀ s∈D, HasDerivAt f (g s) s) (p : ∀ s∈D, g s≠0) : InjOn f D := by
  have v {u v : ℝ} (h : u∈D) (k : v∈D) (w : u<v) (j : f u=f v) : False := by
    have b := c.out h k
    obtain ⟨x,e,m⟩ := exists_hasDerivAt_eq_zero w
      (show ContinuousOn f (Icc u v) from fun s hs => (d s (b hs)).continuousAt.continuousWithinAt)
      j (fun s hs => d s (b (Ioo_subset_Icc_self hs)))
    exact p x (b (Ioo_subset_Icc_self e)) m
  intro u h t k a
  rcases lt_trichotomy u t with l|l|l
  · exact (v h k l a).elim
  · exact l
  · exact (v k h l a.symm).elim

theorem inverse_at (d : IsOpen D) (i : InjOn f D)
    (r : ∀ s∈D, HasStrictDerivAt f (g s) s) (p : ∀ s∈D, g s≠0)
    (x : ℝ) (e : x∈f '' D) :
    HasDerivAt (invFunOn f D) (g (invFunOn f D x))⁻¹ x := by
  obtain ⟨s,h,rfl⟩ := e
  have m := r s h
  have j := p s h
  let a := HasStrictDerivAt.localInverse f (g s) s m j
  have w : a (f s)=s := (m.eventually_left_inverse j).self_of_nhds
  have c : ContinuousAt a (f s) := (m.to_localInverse j).hasDerivAt.continuousAt
  have q := c.eventually (d.mem_nhds (show a (f s)∈D by rwa [w]))
  rw [i.leftInvOn_invFunOn h]
  apply (m.to_localInverse j).hasDerivAt.congr_of_eventuallyEq
  filter_upwards [q,m.eventually_right_inverse j] with y hy u
  change f (a y)=y at u
  exact (congrArg (invFunOn f D) u.symm).trans (i.leftInvOn_invFunOn hy)

namespace Drawing
variable (Z : Drawing) (e : ℂ)

theorem strict (s : ℝ) : HasStrictDerivAt (Z.x e) (Z.speed*Z.h e s) s := by
  have c : ContDiff ℝ ω (Z.x e) := Complex.reCLM.contDiff.comp
    (contDiff_const.mul Z.reg.smooth)
  exact c.contDiffAt.hasStrictDerivAt' (Z.dx e s) (by simp)

end Drawing

end

section

open Function

/-- The inverse is taken on a larger open interval, while endpoints of
the compact subinterval are included in the intersection count. -/
structure Patch (e : ℂ) where
  Z : Drawing
  s : ℝ
  ℓ : ℝ
  pos : 0<ℓ
  axis : ‖e‖≤2
  start : 1≤|Z.h e s|
  width : 8*Z.L*ℓ≤1

namespace Patch
variable {e : ℂ} (A : Patch e)

def arc := Icc A.s (A.s+A.ℓ)
def chart := Ioo (A.s-A.ℓ) (A.s+2*A.ℓ)
def domain := A.Z.x e '' A.arc
def back := invFunOn (A.Z.x e) A.chart
def graph := A.Z.y e ∘ A.back
def H := A.Z.h e ∘ A.back
def V := A.Z.v e ∘ A.back

theorem inset : A.arc ⊆ A.chart := fun _ j =>
  ⟨by linarith only [A.pos,j.1],by linarith only [A.pos,j.2]⟩

theorem safe {s : ℝ} (u : s∈A.chart) : 1/2≤|A.Z.h e s| :=
  Drawing.horizontal A.axis A.start A.width u

theorem regular {s : ℝ} (h : s∈A.chart) : A.Z.speed*A.Z.h e s≠0 :=
  mul_ne_zero A.Z.positive.ne' (abs_pos.mp (lt_of_lt_of_le (by norm_num) (A.safe h)))

theorem unique : InjOn (A.Z.x e) A.chart :=
  injective ordConnected_Ioo (fun s _ => A.Z.dx e s) (fun _ h => A.regular h)

theorem inside {x : ℝ} (d : x∈A.domain) : A.back x∈A.arc ∧ A.Z.x e (A.back x)=x := by
  obtain ⟨s,j,rfl⟩ := d
  have w : A.back (A.Z.x e s)=s := A.unique.leftInvOn_invFunOn (A.inset j)
  rw [w]
  exact ⟨j,rfl⟩

theorem backward {s : ℝ} (h : s∈A.arc) : A.back (A.Z.x e s)=s :=
  A.unique.leftInvOn_invFunOn (A.inset h)

theorem interval : A.domain.OrdConnected :=
  (isPreconnected_Icc.image (A.Z.x e)
    (fun s _ => (A.Z.dx e s).continuousAt.continuousWithinAt)).ordConnected

theorem dh_bound {x : ℝ} (p : x∈A.domain) : 1/2 ≤ |A.H x| :=
  A.safe (A.inset (A.inside p).1)

theorem nonzero {x : ℝ} (p : x∈A.domain) : A.H x ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) (A.dh_bound p))

theorem inv {x : ℝ} (p : x∈A.domain) :
    HasDerivAt A.back (A.Z.speed*A.H x)⁻¹ x :=
  inverse_at isOpen_Ioo A.unique (fun s _ => A.Z.strict e s)
    (fun _ h => A.regular h) x (image_mono A.inset p)

theorem dy {x : ℝ} (p : x∈A.domain) : HasDerivAt A.graph (A.V x/A.H x) x := by
  apply ((A.Z.dy e (A.back x)).comp x (A.inv p)).congr_deriv
  change A.Z.speed*A.V x * (A.Z.speed*A.H x)⁻¹=_
  have a := A.Z.positive.ne'
  have b := A.nonzero p
  field_simp

theorem diameter {a b : ℝ} (p : a∈A.domain) (q : b∈A.domain) :
    b-a≤2*A.Z.speed*A.ℓ := by
  obtain ⟨s,v,rfl⟩ := p
  obtain ⟨t,w,rfl⟩ := q
  apply (le_abs_self _).trans
  apply (Drawing.projected A.axis A.Z s t).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) A.Z.positive.le)
  exact abs_le.mpr ⟨by linarith only [v.2,w.1],by linarith only [v.1,w.2]⟩

end Patch

end

end ClosedSimilarity.ShapeMoments.Contact
