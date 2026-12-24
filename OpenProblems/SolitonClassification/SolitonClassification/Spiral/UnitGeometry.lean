import SolitonClassification.Spiral.ProfileDilation

/-! # Unit-generator normalization preserves the count and primitive geometry -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
namespace Scale
variable (d : Scale) (p : Profile)

def act (z : ℂ) : ℂ := (↑(z.re/d.t):ℂ)+↑(d.σ*z.im/d.t)*Complex.I

theorem components (z : ℂ) :
    (d.act z).re=z.re/d.t ∧ (d.act z).im=d.σ*z.im/d.t := by simp [act]

theorem smooth : ContDiff ℝ ∞ d.act := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => z.re/d.t) :=
    Complex.reCLM.contDiff.div_const _
  have k : ContDiff ℝ ∞ (fun z : ℂ => d.σ*z.im/d.t) :=
    (contDiff_const.mul Complex.imCLM.contDiff).div_const _
  exact (Complex.ofRealCLM.contDiff.comp h).add
    ((Complex.ofRealCLM.contDiff.comp k).mul contDiff_const)

theorem injective : Function.Injective d.act := by
  intro z w e
  have u := congrArg Complex.re e
  have v := congrArg Complex.im e
  rw [(d.components _).1,(d.components _).1] at u
  rw [(d.components _).2,(d.components _).2] at v
  exact Complex.ext ((div_left_inj' d.nz).mp u)
    (mul_left_cancel₀ d.unit ((div_left_inj' d.nz).mp v))

@[simp] theorem zero : d.act 0=0 := by simp [act]
@[simp] theorem neg (z : ℂ) : d.act (-z) = -(d.act z) := by
  simp [act,neg_div]
  ring

variable (r : d.Valid p)

theorem position (s : ℝ) : (d.image p r).X s = d.act (p.X (d.t*s)) := by
  change ((p.c.x (d.t*s)/d.t:ℝ):ℂ)+↑(d.σ*p.c.y (d.t*s)/d.t)*Complex.I =
    d.act ((p.c.x (d.t*s):ℂ)+p.c.y (d.t*s)*Complex.I)
  simp [act]

theorem period (u : ℝ) :
    Function.Periodic (d.image p r).X u ↔ Function.Periodic p.X (d.t*u) := by
  constructor
  · intro h s
    have v := h (s/d.t)
    rw [d.position,d.position,mul_add,mul_div_cancel₀ _ d.nz] at v
    exact d.injective v
  intro h s
  rw [d.position,d.position,mul_add,h (d.t*s)]

theorem twice (q : Twice p) : Twice (d.image p r) := by
  intro s i
  have k : d.t*s∈Ico 0 p.c.period :=
    ⟨mul_nonneg d.pos.le i.1,by rw [mul_comm]; exact (lt_div_iff₀ d.pos).mp i.2⟩
  rw [d.position,show d.act (p.X (d.t*s))=0 ↔ p.X (d.t*s)=0 by
    simpa only [d.zero] using d.injective.eq_iff (a:=p.X (d.t*s)) (b:=0),q _ k]
  change _ ↔ s=0 ∨ s=p.c.period/d.t/2
  rw [mul_eq_zero,or_iff_right d.nz,
    show d.t*s=p.c.period/2 ↔ s=p.c.period/d.t/2 by
      rw [mul_comm,←eq_div_iff d.nz,div_right_comm]]

theorem cos : angleCos (d.image p r)=angleCos p := by
  have k : d.t*(p.c.period/d.t/2)=p.c.period/2 := by field_simp [d.nz]
  simp only [angleCos,image,curve,mul_zero,k]
  congr 1
  linear_combination p.c.ty 0*p.c.ty (p.c.period/2)*d.sign

end Scale

end

/-! ## Simplicity, count and primitive zero-turn geometry after a similarity -/

section
namespace Scale
variable (d : Scale) (p : Profile)

variable (r : d.Valid p)

theorem k_zero (s : ℝ) : (d.image p r).c.k s=0 ↔ p.c.k (d.t*s)=0 := by
  change d.σ*d.t*p.c.k (d.t*s)=0 ↔ _
  rw [mul_eq_zero,or_iff_right (mul_ne_zero d.unit d.nz)]

theorem simple (e : Simple p) : Simple (d.image p r) := by
  intro s i
  exact mul_ne_zero (mul_ne_zero d.unit (pow_ne_zero 2 d.nz))
    (e _ ((d.k_zero p r s).mp i))

theorem roots_bij : BijOn (fun s => d.t*s) (roots (d.image p r)) (roots p) := by
  refine ⟨fun s i => ?_,fun _ _ _ _ k => mul_left_cancel₀ d.nz k,fun t k => ?_⟩
  · exact ⟨⟨mul_nonneg d.pos.le i.1.1,by change d.t*s < p.c.period; rw [mul_comm]; exact (lt_div_iff₀ d.pos).mp i.1.2⟩,
      (d.k_zero p r s).mp i.2⟩
  · refine ⟨t/d.t,⟨⟨div_nonneg k.1.1 d.pos.le,div_lt_div_of_pos_right k.1.2 d.pos⟩,
      (d.k_zero p r _).mpr ?_⟩,mul_div_cancel₀ _ d.nz⟩
    rw [mul_div_cancel₀ _ d.nz]
    exact k.2

theorem count {n : ℕ} (h : Count p n) : Count (d.image p r) n :=
  ⟨d.simple p r h.simple,(d.roots_bij p r).finite_iff_finite.mpr h.finite,
    (d.roots_bij p r).ncard_eq.trans h.exact_count⟩

theorem half : d.t*((d.image p r).c.period/2)=p.c.period/2 := by
  change d.t*(p.c.period/d.t/2)=_
  field_simp [d.nz]

theorem primitive (h : PrimitiveZero p) : PrimitiveZero (d.image p r) := by
  obtain ⟨m,a,b,i,j,l,u,v,w⟩ := h
  have q : d.t*(d.image p r).c.period=p.c.period := mul_div_cancel₀ _ d.nz
  refine ⟨?_,by rw [d.rotation,a,mul_zero],(d.period p r _).mpr (by rw [q];exact b),
    ?_,?_,?_,?_,?_,?_⟩
  · rw [show (d.image p r).X=d.act ∘ (p.X ∘ fun s => d.t*s) from funext (d.position p r)]
    exact d.smooth.comp (m.comp (contDiff_const.mul contDiff_id))
  · intro t y e
    apply (mul_le_mul_iff_right₀ d.pos).mp
    rw [q]
    exact i _ (mul_pos d.pos y) ((d.period p r t).mp e)
  · intro s
    rw [d.position,d.position,mul_neg,j,d.neg]
  · rw [d.position,mul_zero,l,d.zero]
  · rw [d.k_zero,mul_zero,u]
  · rw [d.position,d.half,v,d.zero]
  · rw [d.k_zero,d.half,w]

end Scale

end

/-! ## Profiles with unit generator and either handedness -/

section

variable {p : Profile} {σ : ℝ}
def rateSize (p : Profile) := p.a^2+p.b^2

theorem rateSize_pos (p : Profile) : 0<rateSize p := by
  unfold rateSize
  rcases p.normalized with h|h
  · rw [h]; norm_num
  · rw [h]; positivity

def unitScale (p : Profile) (e : σ^2=1) : Scale :=
  ⟨(√(√(√(rateSize p))))⁻¹,σ,by have := rateSize_pos p; positivity,e⟩

theorem eighth (p : Profile) (e : σ^2=1) :
    (unitScale p e).t^8=(rateSize p)⁻¹ := by
  have h := rateSize_pos p
  change ((√(√(√(rateSize p))))⁻¹)^8=_
  rw [inv_pow,show (8:ℕ)=2*2*2 by decide,pow_mul,pow_mul,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt h.le]

theorem unit_square (p : Profile) (e : σ^2=1) :
    ((unitScale p e).t^4*p.a)^2+((unitScale p e).σ*(unitScale p e).t^4*p.b)^2=1 := by
  let d := unitScale p e
  have q : d.t^8*rateSize p=1 := by rw [eighth,inv_mul_cancel₀ (rateSize_pos p).ne']
  simp only [mul_pow,Scale.sign,one_mul]
  unfold rateSize at q
  change (d.t^4)^2*p.a^2+(d.t^4)^2*p.b^2=1
  linear_combination q

theorem valid (p : Profile) (e : σ^2=1) : (unitScale p e).Valid p := Or.inl (unit_square p e)

def unitProfile (p : Profile) (e : σ^2=1) := (unitScale p e).image p (valid p e)

open ShapeMoments.Shooting (sim)
structure Canonical (w : Profile) (σ : ℝ) : Prop where
  dilation : 0 < w.a
  unit : w.a^2+w.b^2=1
  rotation : 0 < σ*w.b
  primitive : PrimitiveZero w
  center : Twice w
  angle : angleCos w < 1
  asymmetry : ∀ z r : ℂ, (sim true z r '' range w.X ∩ range w.X).Finite

theorem Crossing.canonical (h : Crossing p) (e : σ^2=1) :
    Canonical (unitProfile p e) σ := by
  let d := unitScale p e
  have m := d.pos
  have r : 0<σ*(unitProfile p e).b := by
    change 0<σ*(σ*d.t^4*p.b)
    rw [←mul_assoc,←mul_assoc,←sq,e,one_mul]
    exact mul_pos (pow_pos m _) h.rotation
  refine ⟨?_,unit_square p e,r,d.primitive p (valid p e) h.primitive,
    d.twice p (valid p e) h.center,?_,reflected_finite (right_ne_zero_of_mul r.ne')⟩
  · change 0<d.t^4*p.a
    rw [h.dilation]
    positivity
  · exact (d.cos p (valid p e)).trans_lt h.angle

theorem Count.canonical {n : ℕ} (h : Count p n) (e : σ^2=1) :
    Count (unitProfile p e) n :=
  (unitScale p e).count _ _ h

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Scale.period
#print axioms ClosedSimilarity.Limits.Spiral.Scale.twice
#print axioms ClosedSimilarity.Limits.Spiral.Scale.cos
#print axioms ClosedSimilarity.Limits.Spiral.Scale.count
#print axioms ClosedSimilarity.Limits.Spiral.Scale.primitive
#print axioms ClosedSimilarity.Limits.Spiral.unit_square
#print axioms ClosedSimilarity.Limits.Spiral.Crossing.canonical
#print axioms ClosedSimilarity.Limits.Spiral.Count.canonical
